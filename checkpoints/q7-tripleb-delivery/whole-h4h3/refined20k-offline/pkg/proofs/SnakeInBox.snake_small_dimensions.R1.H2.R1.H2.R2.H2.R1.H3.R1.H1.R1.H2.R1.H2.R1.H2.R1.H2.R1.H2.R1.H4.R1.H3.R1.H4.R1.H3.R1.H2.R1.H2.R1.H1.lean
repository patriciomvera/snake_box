import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x11718d) (leaf 0x13783e))) (.fork (.fork (leaf 0x108159) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c51863)) (.fork (leaf 0x16224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842f85d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x10815d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61d439863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1151c5)) (.fork (leaf 0xe619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15629451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2f45d89b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10c175) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1422741081d)) (.fork (leaf 0x1622b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f63746d8cb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16b6cf29c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1766e55c8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d44c839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10616f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x72064)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1151d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1ca2d452825) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a839) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235469855)) (.fork (leaf 0x1021c437831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f02602)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x202384688a1)) (.fork (leaf 0x15e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x16a2b452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e859) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10915d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1181c5)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1726dd2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x14224447889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123896))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1be36c678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x107131) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13e2744d893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x102175) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x109147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16eed629e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b899)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc641014139826e04e411443a5961a15a4054822c87472b5c29e439d8ad214d21cdc53507330e2c1c4820283d72c4c49681eb12610e5e1c0837f04050b2e48782ca872b10e42228387921e268a1c1c35b06c208a21becfe91ff10af615e8e1886f30af470b4371857a38521acc2bd1c250d5615e8e1085070a0c6984353850634ba1a4c2831a590d161418d2a86830a0c69442898512348a198c2891a410cbe1448d1e865b0a2468e432b8512346a148c2911a090c9e1488d0286430a44680430d852233fa185c29119f90c260058cf4860f0ad464f4305856a3272181c2b519350c0615a8c9885ff0a5463e42a9855231b217ec2a918d50ab61568c5e85730ab462e428b989e0ae41458c4085f70ae461e42f59602219a179cb010bdd0bc658182f083072c0c0c142db85b62c52175c99f17ce268a170c87b145d0b6658380ab05a310f409442cb93ae2672162c7110f2d0b0e3ce87030ecd0b0611d8631122e189a096c12d160d0afe715887d1c590af670680011c1d0ade683870b1a1100be5838129005e04ba158c08d010d00e6588833500720cf2151cc7518ee0a5e31d8b0a815b02b4586429199f208f467d42899a2e1c5468c42859a0e2d7c68441b19a6634d40d8873516110a0e69282471a4d0a066728ce316b232e208ccccd022a333a005c00b19be3334667811b00160acc15a8cdf0232323c64f8cb100160ad414a8cdf023233846628cc7197232b464e82bd1919046e6518b55194904666678ccd190a2d24643400b857e046415a8ca10566324c1588c83055231cc08d8283050a0a24148828100163fdc7fa8c028017002c60842818502307a148c29718510a261488c36850b0a2462342838506315a08dc2a318c9046615a82b3052a0aa41568cb5196e328c6528c9f191e32446428c8718fe31b462f811905160a1461f8c41187630bc08d8c2c8233313c6248c4b02320ada15fc2b505660a546648ccb19720aec6588c9f19220af663e8c75168631da15dccb919462d4465242b9857230ac1188c2c85730a1461742b78d622c1a15acc950486325a159c2950562320214ac2b3056a0a54145828518a2314c6258c3f188230ec617811318590ad61568c6085670aa463742b185620ab41518c6285630aa463842ad98b2000c62d42a998ce08ec63442a385060a5462a428385120a0c622428985220a2461a4291852e0a446134297852e0a8c7fa8ff318010a8e0058c0e852f0a0460e429585060a2c621428385120a0c619428985220a24612429185220a547f98ff117fd0a560058c0c85230a0460d428b85060a14618428385120a0c611428985120a2c7f88fef17f90a2e0058c0a85130a0460c42858506308414282891fda3fac5fc42898016301a142c28118290a0e14182851fde3fb45fd428580163022141cc1705032c0c609400b95fe3012004c0091742002a12ec009173e002a12bc009173a002a127c0091736002a124c0091722002a003c00916ea002a002c0051666001a123c0051662001a121c005165e001a001c005165a001a000c0011656000a11ec0011652000a11dc001164e000a118c001164a000a117cb0516022c7a114cb0315fe2c72103cb01160a2c6a101caff16062c620ffcac3001507ee560800a83f3223c00341f7911a001a0f8c88b000d07ae444800683bb221c00341db910a001a0ecc883000d075e440800683a721fc00341cf9092000a0e6c8450005072641f8002838f20ec00541c19072002a0dfc729000d06f6393800683671c9400341ab8e46001a0d3c721000d068e38f8006833b1c74003419b8e36001a0ccc719000d065e38b8006832b1bd400141938de2000a0c8c6ef0005063e3768002831b195400341858ca6001a0bec651000d05e6326800682eb192c00341718c92001a0b7c647000d0596322800682c3190c003415f8c4a000a0aec6210005056e30e800282b3185c00341578c2a001a0aac613000d054e308800682a31834003413b8c16001a093c607000d049630280068247174c00141218ba2000a08dc5c90005044e2e380028217001c2e280048213001c2e18004820f001c2e080048203001c2df800481fb001c2de800481f3001c2dd800481eb000c2dc800081e7000c2da800081e3000c2d9800081df000c2d8800081db000c2d7800081a716ac00440cf8b520022064c57f001103162ba80088183148c00440bf8a42002205ec44d001102ee185800481730c2400240b7860e001205ac305000902ce17f800481630bf400240af8586000204cc2b70011023e15a8008810b0ac4004408383360012040c199000901fe0cb800480f7065400240798322001203bc18f000901d60c6800480e70584000407182ba0002037c15b000101b60ab800080d705540004069817e0012033c0bd0009019605d800480c702e4002405f816a001202cc0b10009014e0578004809f0214000404d80fe000201ec079000900ee03b8004807301d4002403780e60012019c071000900c60368004805f01ac002402d80d20012015c031000100a60178000804f00b4000402580560002011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xece1d98b1287730ee45894249849211422e3c23b010d0cd619a8b1086670ccc5884487890e2c5223ec47d1629120e2418b148903120458a4485890a2c520f3c1e7161107860f08b0880fb000c03e41e383c62c220f2c1e51611171611e86f6846708cc5864235846a2c3219ec33d16210cee19d8b10866f0cdc58845c38eca2c222e0c761161116fe4688b108b7b097457b45bb91aa2c422d6c7cd161504ae0958b06825304a458345378a6e2c5a2cfc23b0c4d0c8635d8b0686071b0c58342ad8d7a2c1a004c0090b59032e19080cb19da0a046718ce519de1b3c5838ccf19a632f41568ca301c6329208dcca30cf63292065c59f0606333c666811b060633342cf80cb055a32fc65383010aae0a8c17e82b90aee0bec61c8b391875046e65c8cbd02360ab2065cca3019632922dcc29b04e9077e0ef8b088b6f26d433482ea81bf0c8c194820281b7037c06d82028b6b204431c86988b6726745f189a280b72c1c153805b025116c66b387a51ad1163e004858f0b5904be0978b06858b1e7416245af92e625ec59145ab956216a653d8be514e515de2bb8c4c86070c0c66b45a78a363eda2d1c51b1f69167e1818cd885470a8c63c45578aae32222cdcaa514f5165e58680ab054e08b22c8c8d3162107fe5538a7d03fe23a22c5ce7f06c63a022c4ced112da3b4a2c2c8b7064a267a2c1c7b3042208bc2c0c005045115fe6f9829f1be115f66e38da51b5915ee73f88f91d010ce619c8b108af32c4419e8b37067114be1d7852f045d0c26070859904e90c164b4896516450bfe58a82d70a9611fa0d2c509034a135215dc7390e82081a14fc29f16190ad613d826a8567089c1128202852b1d443a9820685232c5422d84dd08fd0a2611885d4850b1d343a282068507245c48a820682330f5c1e98b20822326845f7899c80170a142bc828305120aa468a8291060a0bfc005829505660ad467a8ce319ee328c15d8111194a33943408c76822331f46488119194a328c6728ce3190a321c08886a1160d046664f8c8d193a32cc662811919b50bfe17f8cad06120a04660430586120a041828cc519ba002c67b4579836234fa142cd531aa215e46a082851a8515e61548d1106620d4c193c1b11a790aa61938579060633741548305198d15e6679830319ae33346678cf119ca2d6c67143038552330c66082bb055b0a2c65442a985160bfc657428b860615e42bd82a9055a15dc145457b854631ea2bcc557191515de62486031895001e6ff80071c0115d671c80051c7515ae72388b71c91157e2af8b071e161104784455f9e1227a4785455b962a3e042708f828a372c5c7d8851b1f5d15667ec825d1fb50c1e7f080091fc50c1617f8cb3060e155c1598c8e85ff0c142ac82a305fd15662ab8c8c845b08b45864557990a02b4643455599c6339437186dd045d154673c8e8d1d1e39fc7408e73170a39aa2a7c5db0d29113658885e7137611322a6c22f048608a22a2c2e706460b1a074c02301d114ee2f087688a631c443ca452f90b22362296cf5f09623d82293c6590bb617521b5c36b11f22c420acc793033205641174171960e05c40c286bc8a4b24ac58945238f962c2a0ccc78f03321e4a11fc36d06ca08a211ccb0d046a08b40518229047e08e45904521814608a228fcb0d046608b403c8182846f08dc586451d94ea2f3c53e451b8a9a2c5228cc53b162d14561e280b30795068e3b18b08832f065c0d187908a272c1c35f816501731b24117403996220cf401c8b15090e11fc05c8081045114460bf822c8a1f22a445782068a1b033406882028a1711b4235820282cb2c1c35f81650d75140e1c1833689fb09ac13a8b73101513de4968b1289e72a4454a8b1505ae0cd2277c97912fe08ba273c9a5177e269a271ca0714e513862798a93162113665888b1303d624b416d82f489a70a840d083be89a314bc295826888cf0dcc23344cf939e277459142e585ca0f941e344cb8dca1b9c59144c9913a081a25fcfb90ae23eea25eca051406081a251c38d070a197425144b39ada360a098c131160d12be49a8b12895b12d459044ab8e2628ba254cf97049e3e62253cb6d04d504ce583829b0265129614c84428947225c4d243db9da20f6c76944a19ebe3d845298a55045d127e0998b06893b115458a449986e614ea24bc73314f112567518eb8839b073410344939e2e092478c44739f7e11ca246cb890a79122e22d853688f321dc0e68a3488ef095c7e5447384ae3f22238c82b106a110c586418f839e063a237c6c117521b0a16ec2dd162911a6584876303461d82224c9e90c021122233c54b0a71061e28b818688bf2ad453b444f9ebe12a47b0444d962223445f088ce84af3f0c12b8fc488931124583444b9376108a224c6bb176e1af2222c6630d29110e10e8268885b1ccc53f44238cba277c4d0440982fa069c11744078f1e2f243c843ff8d2a2edc34943fd830a08ba0c7c18f040d0f7640b83dc87570eac58943f595221ccc55a83f1913229da1f7caef114229da1f6c539162d0f8e42988d087bb26ec334869487830c54187820286330c7c18c43bf84e62dc413643b787b20f5411443b591ce2f7447543af91ee23c411743ad839e081c5048b17162a152c29b43a7939a2764591439192ce0e9a1c7c38f0722080a1d5c1eb12620e9e4b5822e8633)) (q (ReplayFast.packedGroup 6 0x365c6d645bb8b222f542dd46e79622178c2c886e702ae2ebc34d46f384d22d9c13746f18bc61b2434d41a589be069227cc4f909a91bbe4e285e70ddb18e440d86948dd71ccc3a782b516111ba62ae8b2083032c342b781810b2d154e56b855316251b9e0ab81530d2d1b9636386330d311b5e29a856916191b5658884e500960cd2309c21d0c251b4e407872f10151b4658481e116ba079a362cb1305aa0f541dc46c38bba0a22360c7470e86081a0acc8e311ce075c0ac46bf8e922ad453946bd866e2de419d46bb901e1cf4405452f8a5e2c4235acb130c6e17640c685cc8d63214c2a2461381aa184a356c569162d058e10c8162846f2c3411a8b4b046d111e2238aa28d5305ac0f246a3843a2c3231dcb170ad214d430fc2230442080a30ecb110086185a100c1fd04020eda30dc17b08a118660fe82010451185e58882d709e20cd230ac4630a961502309c29904f6068413a45538aa62c52308c611136e10845894611937a2c4216dc2db10c22c42307cedf1dc20f6c7628ea71d610d667958eff06b1183676b8eea8c173ab476346099d5a3b02303ce851d35181672d8e6e8ad7396c73a435586aa15aa2fbcdbd1ba117c66de8dd68b4f364c6d445839b2636ba195c32b1b0506c60d88d5e8aff351c6af45759a8e35622b9c55f1eca187c7a6455f8a9a187c7a8454d8abe153430e8f2c8abf157c79e454d8a9a0d6430d8f008a9b0cb430c8eec865b0bf430b8ed885fb0bf430a8ec285fb0bf43098eae85fb0afc3088e9c857f001c2bf8e86800f001c2ba8e70800f0afc17e832d000e388a15fc2bf1cb90bf62a682fd0c1e37a22a6c3410c1a374a1a0c3410c1636fa1a0c3410c1236aa1a0c3410c0e36521a0c32b0c0a3612195c2b1068235ba158c1b10656356a10dc23b00260e5c15841b1861606c46a44035801e0034118805d078200d2043c23b019a023410d808686cb0db447f890906ca15322acc7ab0412160a28bc8370be1111e4f58868855f27ac486418b855e062a215c44708550bde22382f6812f111c04b42178a2e085a04ac57301290a2e145863a85730a2c66982b90bee33aa185c28b0616156466a45778aee169a313c5770c4d188e31186268d433d6c7b8468d9eba3dba345cf5b1edd1a1e7998f488d073ccc7a346819dea0de2339cecf1dc919be7668ee48cd73b3c77146579d9a3b8a32acea31d75194e7528eb88ca339ec748464f9cfa3a42326ce7d1d25192e1a48e66857b377415e46499bbe0af2323cdb51b9119166c58d9e8c8736346d0400b801635ea320c00b1af118ee669830a851718ec1458caa8c77329c65f462b9f9e18aa1a9cfcd0c550cc67e78fd4864f3f347ea40cb8196358a17dc0cb1ac1002e065800b1ac90aa617d8d4a819718ec19383530662032c1548d128c770bec6a7463185f63532315cfd1060d11de7e084768b4f3eb42d346279f56169a2d1cfa90b4518967d385a28aef3dfc2bb46239efa15da2abcf7b0aad18867bc855688833ddc220461f9e72157e30e8f2886f33c1c1bc43719e0a0dc2249cf030926157c788449389263c7a30ec61b0c3a3bf42af8f0c8c3b124c78d461b9dd2186676a86179d7e185675586139d321846741857f9cda15d615f8e58869338a41a443459c4e0d12197ce25065d15ae710832c857f001c2b585751c3e0afc71745758aea38f22b5c56b1c950af66f782bc861b37b418643019bd60c021aacde705f9001e3078355000e37942bf8df4800f001c701460f9b9e18366dd860b9b4e18266c886079b0218166b583419aae0cae0d88d44861733a415c41b18bee06c41a0832b1a16339c18541b1836234da2fbccd10ab3329c65d42a398760a8a1becc3905450c1e1be83070ab23f7a183c3071fcd0df61be85f70ab23f722fbc3071fc915de2bb8f950ab63e2a2bbc4a91f41155e2ab8f930ab63e222abc4a91f3d11062208f910ab63e1a220c4a91f390de61bc855f1e290de62498f2286e30dc42af8f1286e3124c790435986b2157c787435989263c721a4c34906b20afc71b43598aea39121a4c56b1ca50d161a28349057e38d21a4c5751c850d162b58e50865f0cbc1a282bf1c650d162ba8e40865f15ac727432d865a0cbc15f8e30865f15d471f432d8ad6393215ec2bd065a15fc6fe432d800e382a186c379061a15fc6fd430d800e3822180c371060215fc6fc4301800e381a17ec35905fa15fc6fb42fd800e381217dc2fb0692032c687832e85f706c469d42b985720d14196830d1a190ae60d88d3885470c042ab82a305fa0ae417d8576873727a42208b06836f2c5c2b4839a82c708f40db817b02c5151600088a710ee212a298c79d0a6114fe000854488b308f422c816902c514ee58487a10a75030e11d80c3014a021a233cb1706e6152c2338b710a7d149e2338b1688af08c429342c780020b3422b82c68893112458342c385862c221c6cb17071a0e72160c67d0f760b022fac3cf168e0f222f9c69717621a722f7c99f177a269a2f6cb0b0faa2ecc3e94539962e14fc5b885388a7b14f458b45358a6a2c5a2efc53f162d17663e88b0a8baf1f3c58545d58ed22c221d8c3b116251696000884a849f093c563425d84ba16922e9c933162517464978b1283071c540c145cf80020b1a2e6c9311625172e00186188b93235c588447f88fe2c52228c23d02c5) (q (ReplayFast.packedGroup 6 0x18341ac486787863af2431c91910c52196088886386e62c4a430c8b30529217e1b98b128993228c264485d962e14dc5c5853c90b7277c33fc60111cd19f633f867d09790c8658389df0641215e3a88a0514e5215644c85bf14f9214658481e7167607922a9c5531615213e3a28ab1140a29ea426c839040e22cc4ce484b960e0a6c09742e1955e0b82424c1a9035a080a423cab1108b0a14539484386e62c4c48c85b6908336b46e045c19612179c2e047078cc21c1a41fcf6b0c411fa64ef8b068cdb19b43f4483d93622c4241dc9a7177226723b0c761162520e648d891d040d20de459891b133d1d06020833489b7136c3a0483584e22d3c134446f88de2c1a419c5ff0e631cc42ed828890630e6c4ef802e905f26ec2f386968a5b26d44cf4511961a15bc28844ad9ebe3d8429684ac905336dc3d88db88e172c4419c8b77066d140e58884dd0a05082e105820f164105b60b6870b1611209e05385c68fe312dc1148a530fe1106e20d8b20904719847a1481f8156201a40ac635045d204e05c8302901b19fc33e820685ab2c4c16a83b2901304a45a6812a900f0f2c5be83c887672c4c1dc8b410765201605583ca900702ac5834801902218e434a47ff80060f94114450396220c4c28147f1800608ba3f7cb11162a0b5c01c47eb90f216923f4c9bb133d1f9e105820f023110b655888a108590f762f383dc8fc702ac095416d82da2c523efc73b005e145411447dd9cd63a24745857b1cae181210fc21f16191cee5838137014204ba27cc8290e75135e26b84f88fb72c5c10e839c8413359c6b48209042208a23ecc43d01560f1205cc6c7017101ee0ef807b03c11f5e44b87d5937626823e9c0bb04511b4e41586d289172c5c2a5848a8fa306b40ef43f38c220e6c1f989a68f9f091c117475586fa1dbc3918e8f1d423a243aa467386fa1dbc39186728dff0df437f455f8ede1c8c1518709056e157a340c76f0d010d66391876f06b1153615b87230ede0a8c384854d1ea9124e3b784928c630adc31843558e120d52197c709065d0d0615b82a30682375a1a2c7090689192e384864a85f70adc17d42a9856e0aa20d8c2a3056e06c2065c2b70195001e15b87090546001a17ec2a30e120adc17e42bf85460adc38482bf1d351f2e15182b706823742195c2b705460caa158c2b705460ac2185c2b705460c2a140c2b705460a02322c00b0c89190e00586428c470df4311457786fa15da313c37d0c4d155e1be85568c430df431046878e461a1a341c7230d050dc63b7837086f31dbc77b83788f8f1c8c79746618e463cc216ec6610cca081a16dc2db05ba2c4a176c2ed07891f16408879a806f077c01b81e48f8706d40dc82028cb319643a686c28f83070c0e282028f7f15f46c78d968f631f943f0822e8f5b2c1c21e812f025a029c02e82028f531de41248b208f4b2c2413d81af03bd1e6e415874910151ca643b87288f3317445ea85cc8f1b0f7c05a822886cb39fc1b28e808ec326d43b046bd9622010435e43e78c022ae447143df87be0f9c590431d96220d84023833a862f0c5c18e82028f0f33943678ce28f0706ec3c0c29904e1170640d85c08eff0a6c063826e8efb0a8c15b82b10b6212ca3bdc9b50cce267a3bcc35d06be2c823bbc9d713511dd602584f103d11db62c58e731caa397a3b4c4770c4a11cc3b64641913229e2005c2b70c821dd46aa87710ed2002a3bac2fb00151dc61028d408e473c945038f26856f2c546838d090e460adc585472382da2c221becab51f190a8e39182a30bd20df2391cb090e460a8c2f5837c8e472c441be805105451c263848b130e451dbe77d81571df11db67eb862a8ed30aa40654767835e1d9628084d48eaf16c46a1415f82be057419046a983fa1aa237dc0c70df519d633a85fb05111bc63ab8a3681af035c06a899e8ce319c433a82068d9b2ad447146c98d92178c3788baf0d2d1b2e36586cd16451d8e58982db0ec318e427b475f9036179c1ff442d952210b23aec87b147516fe2708b148b232ad430088e2884316440ee85be834f16b40d385d882af055c4e584211621055e4e48b1282a7055c0a98692813b066c3c84089813a02223abc1db145d1c7e2a1854082c3058438f45c996220ebc2e447559d3e19ce75b8ec90ce51d2e55d88e68e872c243ce870305862e9c2ea42ad811a030a145c161055a0a2a3a0c4d716411c5e14c8716855b05bc0be82ac8e7f1e74117473b8f3e1e4a2ebcf6b1eda113c7a58f5286db213c2d242b986da0cca0b0c17502c20ab2145cb0b0bae2f042ec428185160a0415c47399cbe39ca102cd67040a35a230cced107d63b4a022cb090452186402286d0837b1c4451b81bd0f2d1cd679f8f528e5b2c1c386c0ab0251170e38685c289df359c3d98d68831b3b442778ed282f306340bc85cc8e572a4453a472990a61692393c8e717b623a2392cd670f5635a2391ce1b05ba3872384ce1b05b63872339c6730c1e1a04778868306e21c222e4c22f0a5e21645d385c88e431804583471f82e2173238ec5c5040d1c6e58382a102511c667648ede811302242e34717837609a2387c29b08851c365e081a28e131a2c79886ff0e0f3d0c382cf571ed51c0643d8aaf11d91bfe311862108ee1894193847306a51bee13d84d28df30a6c58346f795221ccc5588a768deb) (ReplayFast.packedGroup 6 0x1da640889b50cd21f2236acaed0f79066e0cd81bf14690afe58884170da9001e4e9890d0236001c30389e7057d189e25f86270ed127c64ef89ef915626822f8c5f1060127b6584804b042f2c240b484f103bd085610b8214887710ec00449eb82ca05624f4cb1109e20cca4f3c8691cd512fe25f8b0c8c87274c6c486428afb36cc2be49e58d322e9434e49e1848a2c323e4c7c90b6a1a54204c151081127762d684090bb1186e0b4861a93ab2c4c48789b50b99274e6be821f1afd1efe6d28db10f7d274658b854b06f614da4e5cb17070a15a44bbcb1712ee14d24e4c03b0451271e02483610e15008e16b889100460cd24e1c8231ead270658b845b137f2c5c2b485268e83107c3a044979522125a4dec7490b550a4658a82d7052126e63998972935b17dc1aa499d962208a40238502915b2c5416b88ac86eb17a40288b08810f02a41ba808693370a6c44686f2915b152c24348a38cce26ec45189a09067199c456883287770edc1b983ba9333046c2d88b090412221444449979b6e09046dc4841848a363c6dc8d971081265614d80e10de5264e14d81af04f6031c2ca8274932305ac0f145a5840e20e42d2498f8ad2165a4c6c11b160e33343c382b086170c2c08dcca3194a046c0718b06931736646d68930893315a424c49898ad20dcc340498593620a0c2f7498393be23ba494c0ab1251260644a8e7692fb20b459149798a96116c2458b6f0bbd25de5ca851892eb1ee43dd82068ba32c4c2928bef0ba10c2e18582810f0e333a257cb13136212ba4b9ca7b17d629e24b8ca3517be28da479c69b0d32221c028882103bd103620688f28fa32c2401f87d08e970f944bc874a8d8717fc33386c28adf0bbc2b787d886872c4416b861706860cca4b7ce7f047e3a022a8ce8d0aa239fc74089091cbe23fc4148967860237046ea495f9cfe256e3f88e8080632c2402481e1007600c4095495180e208b24a3c671110524f61e28b87078d0d3e58a845505fd0d1e1a78347067123c62b588f08f9f05a423f40638762018c1dc445982fe1162180c68706010d563438354861b1a1c18646498d0e192215ec6870579001e3438006857f1a1c15f45118a220864586474b8f9e08a2280c5010e9524ee5578a7c828f10c40a38134927301dc03a81e482b3277c0ac425d8a9209723c1c5950f0524de1cc83ec926b2c1c055884a908b2ad4422437786ee246458947a588220dbc2054707938a179c34a46539cbe39e42a8864d1d42194c75a86571d921a0c76f868b06e21c1c37f471b960e018438d45e59612012c3d245bb96220ebc29785e50b7524ce2708a0708fd22c62fc88b08f4f1ec458547978e221e9c3cb47838f062d3c38b47b79ace1edc6b449099cfe242474049319b86363c2d344e79362225c27347999ebe3d8452a8798925f05b423f492d9042232a0b6c16d161524ae2fc87a10f25205640a8b1280f32c3414d823300f208b2040c081090d205640a83aa92530a6c1164927960e2c3404f829b026624960328232884b027c24f441b884a106a491c6f90de50b2e45582ca924302ac21a83c4923f2c5c42e8b0b0aa6152c3b046d98db21b7c25046879bc620846f040cb8d0e032c4898d5c8197032c6ba49139ace35a45b58d54921b3a5c74a837712322c4a3cccf5f0f323d8220cc6650d8505560aa822e881f102c20c840f1641241e5f589a2920b18bc2cf490394fa2f2c53942b38566224422849019a8615fc5848d711ae608146aa8574894f0a7c14d87210f2509b6253826c91fb2c4c4db85cc8a5b0a0c29648fb86e6218c2968b1291f3214c14185a491d72ac4203428985121b0c475445781e2115a47bc1850d2523ce20a8b2088af0aec22b48f19d12162c3ee48eb80a22c42465c26b16a609c2323c6471b4a36c234bc5950a1614d2340c8910a9614e20bac69702ea1a52330c21d0efd0de63408660865f0de4330430186020cba17dc2fb1ae91a1e0658d768cc3198434343498cc23d121a2c3450e120d2473448a5868a399244ac3451cc5210e07288ca8cbf038c32f8b068cf7038c33d8b0690432084585467981c619e458347c581e203b445a88468cb7196c3e246b58d6a2c2a3dec38510851aa63548b088e53225439446eb8e921baa309c5990c251b5e58b87bd0dad1ac648a86b08437003410d45fb914a17ea3f8c8ff047e24243e7479989721fc239bc799162516ee2dd8b108b8b1ee437e87370b89024e14b8aff01250bd616d82f48aff18c42bf48db936a19744d148d9960e027c097481990321a6246bc8b51166081a098cb0702622d4c09548d5817e2c82469c0d90b8d234658b85950a6d0dc67788370919f18043c748cd940e14da0cccab10331232e07382028cb3179c2f483348bf717ec32c48c58de208ba458c7a10f2916f656885bc912716742cc883a912311842318202911f10e42054387936a0e1a446c0d901ba080a445cb07025e2cf409846838d021a0a439c8a116210dae439836b16412226158832b096608146aa483d936a268a24fcb07025e2cfc24f47c79db6124e3e38eef09251616189883d0b09221e34c8ba30d351cfe3d0873e910b339467181430f0e2c1a441c8ab13be267242fc86305d626c442f4881915620ea43fc3571cd50dae73f836b1d0121ce7408e7f06ce21b62bd8b1090d339fc5c28e808c1b)))) (q (q (ReplayFast.packedGroup 6 0x19743878b06810b021458a43fb91560e4e4ef89a4816f054434c40b1816202da1b3c9b50d290afe48785d883b73b4476986190ffe063205bc0b7078d03a60ed80e884971eac3d9822e833306644f28b10846b36dc6e041b3886a1c320cbc1eb07f902760cb8523036602720ccc5f306ea05e64f288a90d31058e0f58179045d03ae443869b0bd6077a069c55d0e3d033e13b828f04e1021658b8085043a2c32060c9df0945021658b80eb1232021406988a1138a0afc26084c709862c3458586390182130c15f8b0d161618e426384c1010a034c45080eb019e2c5c48c89c509762af432f866d134a29bc52f8a69042a277c0b4845102c62c1c500871506e6247c46580c70e6e208437786950eee27942f188c903c60614297819b0f56237c3ca40c1856a09ac252870f10422c1c0c3865d018226944f2885d06e606642a981ea83331a9c05c86ab0331033e58b8919138a159c22c8b0b0a7a18e42a58215056a1bcc1358821019d085648c865f134a277c1c4888d160d03ae0758b0c83df22843a686c2824f049c34941e99496294459141878cce177434a40eb8982130c3ed40d3962e034c10e8b0c81d323a45d588ec81a7130c4e58b0c819f0a6c2b38b070746277c30083ff09ee22e42804085962e021410e8b0c818b294c11740c194de1d1429640bf921e275c4d240bd8bfe0a22042cb11162e0afc26084bb098a131c26180bd056a1bcc13580d3010a2c2c410827d0c72235406289b50bd201441ff8b070e1e2c3205ec65f017a0afc26084bb098e130c4da80c1017e09dc138828f1619030658b80d3019e20d413889770a7a2c2c41089190aa6152c31c86990d2a17b40f584090b5902fe26084bb098a130c0608775057e05a45888b17098212ec26284c70986232c583885d0a86151c07480bf030e2c82074c339008606dc58640c1936a197c58884c10976131426180c50182208413e827b161618e434a83750bd1030626184bb0982031407589b50cbe2c4458b82bf098a131c4658271160e217458585530a96151c31c81e9018207bc5908187067215e4024804311e603a458641d18c4a11ca0c3cabd14160d9c455885a82e726645f5853e81d72c4458b84c1097613142618abd080603841fd85370a6a2c1c19e85430a8e033c05f8a0b11562c841b3885a817b0afc26084bb098a131c261821f01d6235410f82bf098e130c05e827704e20a3c58640bd8cbe26d40758b0b0c7205ac0b4816d043e2c5c26084bb098a130c0b9882103a209f413d824b0d321a5419a833902a20e4c1fd80bd017e109c2148187042a2c8428384ff019e060c4bb83a31232148c0f587b1046905ce15f80eb0cbe26d40b4821f162e130426384c3119609c458380d310ba150c2a3817309112356379826b01a602143bac1d104fa08542f4c335067202f446a453f936a243c4ff421594122c320b9cb11098212ec2628abd0806210c1fd85cf0a7e0cf4455887d017e277c590836711d903ae58b84c3043e12ec15f8b0b0c722c4426284c7136a03ac4da8b170986087c260885d0a8e152c25d80c51616280431c8b11098a131c55e865f02e6208413b827b0d321a540a88375066a0ce41fd80bd017e2c8428384ff019e22ac4bb891911f623f40f589a514de29a40c2822f03361c4446f87950a6227da0b9c65f136a130c10f82bf098e232c58384890986087c4e58b0c81d70ad4135882101d6087c26384c304d62084379808501a60ad458b84c110ba151c25d80c51622131405f8b21017a0cd402883ff160e1c3c58640eb867201441ff8b070e1e2c32074cb070cbe0e340db81eb002611440b980b901d21eac10a80ea83d31dd40f281e90bd21bb2244c4c3043e130445589df134a0e3458640c5962e150c24480c50a79282e282877894132c5c2a1855d0a7928062a9847e93ff19744ed89a49333243c4ed88da9113274c4cc4653921a12fc329435993a6046c444432d921a046c4e9868706b21c2415182b7065a3baa3aac90d097e1d523bec9d302361df2339c4bf0ce51bfe25f86fe8abf274c08d890d0d0e157a220c90d13a6046c343837d056e1c8c3b78709054615cc220454d921a274c08d86870a99181e48686068683046c4e983408cab243432a4495921a12520d8c11b03610bf648689d302361a1c17e47cb8236274c3e5432b8236274c19542b182360ac2140c11b050112ce4e984b28c8b274c322400b93a6002c6c58da088ef12fc23b4473897e11ca4fec90d1d3d27ee4e98d8893c7274c6c347c9921a3a823bbc9c50bd61a522ecc8ab0eed0afe58682bf1232130426187da8917278c2fe88e2857f2c3426184c1162e15a4585863910220afc245892f136a2bb433488b5043a25d44e083a30cb616b42ec81eb160e264c3e4448b962e0e143ed43938726122a4fcc153072208bc0ee85d28bbf2c5c2ef8b6f0a6d27de3d581e293bb07ac4ee46e98ac61ba24fac711037e25c2497c9b515da19a44cf4035808600d2454c157066917b62ec85ed0aa624ba3b4c9e30b211b5657685b6857f2c5c58584c109860afc36b8aed0f7906ae0b9845083371c440cd8a350356148a15fcb0d14061ca44548877161618e4408836d098a0afc26084c30aa62c5c3b48b6f0daa177a3b4c55310b90afe2d685d915da1da415f85b68eef26d457686690eed27ce57686691015) (ReplayFast.packedGroup 6 0x269a105c20b0451131650389bc8977154c2a584f681c7038c25d8b0d162e2c5410e89ca8977166458b44b7829614fa186c4bd0b51048e482820681c7038c0918aed03f219f44de412381c626c475e8b0902462c5c2ce8b0d0ad2087458a897707160e24424830d04f6198415a84bb160d0c3658b821d161215a458a897707160e24424830d094a122c4788b06861b350c15480cb0c8627ec6c78d9b0c8e373415e8cb9061624044f18d970afa37641868345162e15a410e8b1512ee0e2c5848389109222844d88b0b0c7212dc1b98ea71e6e3e8c7738f4b1ee635542ba87f10b0615ec30d8b0711961c3c4cd88210cf6118c34a84cf0746247c2f188c903d6395441488951b8236943278dd50b4e125418085f71cbe0d5426244c78f662c1a262ce790e95122e10e899b02f60aca20bc5ff09790ace06c80dd111a05a4159412381c6228455e81f9098e120c45081230e8a1ec414241f583ea2c1a1a3c4c5160d03a643880e914710cd602489e8833f067c20b40e3961618e40718811162e0d1c1c28b0d0ad22c2458a8b1109e22c5c33489b5043a0cd44bb4451962e08742cc8976868f1b5407141f581560a9c40440e3961a038c58b821d0b32272c58a40e3962e2c3410e856916222c2458a80e3009609ec0fa859d12ee0e2c1c488490a8907d62458abd08a1038e5848b11162a13c458b8b0d043a15a47a58d8f16163dcc31c89b50ce616745f5897706e60e2c1c488491e6e12dc4788b071336232c387816908c620840718a0111e61a5426781eb00a205441a388291cd607d2339c48b157a22ac241462580860ce2245cb17161a08742b4848b070a16644bb8b1489172c243a78b17161a08742b48b110916167458a897707121894025827b0a89189658b8b0d043a15a4245859d16121d3c6c78b1512ee0e241b98b1109e22fac7a58b0b1ee618e44da84b711e22c1c465870f13362084071816908c61a6434a84cf140201440a881eb068e20a473581f51e6d151610b886889df36946e0893109de20a225bcccf199a24b4312448b96122c4458a84f10e9e2c5c586821d0ad22af425b867b0cba198c09183ff160e12f449480ab05361c5403c8233115620ec1cd8831025e019411482850a2a1514299852b091611e225bc9b505d5122e25b8486848b0d542fb82419b6e36e4414824504821602205c3491ead0fe6219831108150cd6588840507f2122c19a83750d29194e13b82748aa322444e844519156120a10ac21d093107d658b81f5043a2c320faccb9061624044f18d97136a3b9c58b8dcd1a862c242a88dad0b06368c3f88569053615d44bb86f31aaa08540d081f502d2118c22845519cae350c15480cb0c8627ec6cd8647057a192c185890113c6365c2be8dd9061a225473b864d1f462c5c75e8dc10aa237543e483010caa19cc72f865313fa39cc75386cb0a9612646d14483936a29cc4cf877b0cc612f223ec483172a11f23f8ccb91a8621bc25980051111133e7b08f5f14a2292c45582eb134a2b8c26786d910311b2e6a18b090d961fc41aa8107021217dc2aa83590b4d1fc65888d4316121b2c74483551cfe3a042fb87f10b4e22141ac49a9850a21dc1f348f1936a186a277c4ef09651b2e72b88f116210bd652486ca83a7074c17a46258cba18944d240b7816e1a524adc87d127921a628682b48fbb27f443487dc91fb39cc3f548fb82822c820fcc9b11142267a074c1f901d1237e14285a891ab0a4c13948c59bb20c32353c3eb0d4d122e588804b091522e603d838285db1594101839905d922a66b889e290df32e46a18b0909660d643928554901b06a422c47ab87161eaa3ffc5591ad11fae74489fc8f670a9c16c47b18cc614b23d5c0a707891dd60bd85968eab12e47b0474b8ad61d52394c0db104d194e73b864d092a395c75e8e5f0ca639cc7688ed30eaa25fc73f8e770c9a125472b8b111d7a397c3298e730c32256c3aa471f89663662386c515078a0bc643e82f08e0b24cc53b46ff8966169a290c3b70a41168e7688ed30c321a9a239c5a308e5181e302895f0c0d1b0e7308e728d4f25fc3a546598926397c76d8e731d8a189e74489fd1d6100de01b82288c4b1abc34c461b8cba0fea2aec8231f461572290c3cf07960b8c290460d9baa0c022f9c4b31b3236b22f6c2e7078917a6588804906c20ce22ecc0ab00f115767ab8f6b0c42189a2a1c5bf12e514fe0a68b208a5f02ac02d433b86762c42292c2e70b9d0cee19e8b3b067506f60de88c48a031a2c41187050dfd12e625b84b9045113fe40682ca898f280c39444178442186a205c385082e035420544c581562022261c9b1114226a2260cad115962c8a25dc0d50cf60fea251c6050c0d07c642987ea83a707c40e98a3489172c4420b83348913143c2454403962e0dec4bc432d9b6e27846dc4085810a130c2638b0d162e197c1ff42fd865a0bf475e85890c190e764948b0c86db21bc1b641dd83ba14920ccc38507390436584879d0e06175207bc38511f502160428b0901ee206c58540f7810a2c245868403162e087426184c1071a22ac3998b15136a12ec26284c7161618e44e589bf0ad2267c1d18a5f0b9a07ac20482c3045e061434f81990cb2043407b826c88530384387440996121e842f081a288072c3458b84c1098608741c68b151156272c49743ff8cd2)) (q (ReplayFast.packedGroup 6 0xfb2069c0d3162d10ee4e285e70d25068e317870682ab179c0d140d395da034c0aa8b0b0f7210ec0698b0d043e2c542c989ca887726d433486ed0bb625d4459852c82ab05542b08b0c82ab06ec0698b1508b62bb4284815512320e1458587b90f7610ec58884dd09aa165221dc9b1099217ba0aac0d3162a116c58586d70b29034e58a80d3102e19a40dd873d136a116c2848595034a13542df84dd10e60552069c0d30ac22c32040c08108fd103e48788f881a716540698677162a116c576850912f21a8c58684dd16220e340fc40d38cee2c5422d8aed0a12164c39e83851616203c0dd80d50d46202c26b8b0d09fa0a7c0698279087610cc2074437886e158c2c746358172221a234c4950cad1086317888682ab2c4438385e7105e18d423481a3084205524bcc4d503750f7631c83dc8ac32c1c03082a712f110ee2b0843a930f15fc2d888a8926f15a449b4425960e04dc2124979960e10f41a342f18b3a2c5a057c0af05e125ae4488b149293281c5394665922a245c576829509c5177633285dc8c4b0c2c4a44045938a189200dc01b0032007402249619d1a1952028c08500a125762bd8e56929315fc45447058e0a29ca499c595162d1dd6455841710891c8611380d90de518960c3828280db01b449940f981f206322fac9771629112658883150c490f3e758836b0fd50c8639083208743031c3ba436f86de0e841e785f508920f22198c3310c5524c640889f2925b26d41ff80be834f069c58549298aa6177a1f2c38507c924266d28300883317fc20c43e5886a1fa2105c3e50415209e583882b13be27aa111c8a51ced030e11180c2834f18e440881a68e3b0e6441346c18d821c7226cc63509b1201667284cb19c51fa62b488048eeb19ec3ba43938cba0e4a3bac7e913490886586856904421dd2193c32706a5126e3888a30846b126c11a45dd938a17744004907850215d23c0ce8d11e10fae0d0878087c31fac30d89090c0a20a44d6420b87d60f8410540bb81760b8c1e3490586e604641e548f993ae139a277cecb1dbd08366b3820d1ad112be4d884af1766174a24dcda5161a13bc24d8930902b041c07c88148fff1ffc6b3489d90920efa125cd67049635a2324c89d01ea23e22a2c0ed0a890d163248344857b0af41a2464b8c92192a3e4c2bd0c950cc623b8330864f11dc19346558f921952480c7c91d6d23c63e48eb485f70bec4fd40cb819627ea444cd7313c515c62b88b0c85e70bcc58a448b89161c3a011c023162122064fc8b128bef031c2fb45518aa22c5a3f8c7f1162d03064dd80c08d031a0458b46978d2e2c5a1ffc67b07fd21be4e38b1090d7263c58647418e822c42427c21d1325129e4bc8b168933126458b445781da115a1fcc299094d0a1e4108286833f118c0cf4035835a00d21aac3f906a91e5e44887f088fb11f458a424992da09222fbc27b0bed173e412879683d307a47b0412d80ae052409642df85be173a420caed03f1014607182bf00a10ae602482b88f971f2c1aa47558eaa3d7a418caed115629ca40ccdc10be120266d2898a8683091c1c8430186820c023f8c54b072e177a3d9c8910a6d1c064eb8700891321ec24447ab8cc6199c10341218242081a3b4c54b10b91b564eb88808987276c26146cb962a152c1cb88cc8a2f22442ef42f3962e152c2ef82f308fd13664b585d2896712cc2c144838536087437944478cc6235a1fccd8f0f950bce0b4839680a30fe402880e316122af417943f9962e1664586821d13962c520a8c59902a10bce5858b17136205cc58382f30b3a18e458a8b0d0ad2087414d89770de60dcc1c5865f01ba22443d8874a85e722840fc877b0906198c14284bd03e101460288b0a83a722ac3654051962e2c440718b0900a209ec0e9859907f222ac3658b070cc22c320e9cb0900a209ec58b8abd0daa2c1c0638b0d053619841df859d0e9e22ac2414051962e2c2436a8b0700a216645868151843a2652028cb07162e038c5848abd136a2c342b4821d0536014443c8a03116624a438a8a2f12c2224c3d989a480a32c5c586821d0ad22af40718b07162a26d431c8b0900a22c5c10e8569136a0dcc2338977140e16740a8866305d50546455884680a3074c1c4876916120e241c58849043a15a45888b1509e226d431c80ed0cc6111c4cd88cb08c605a441083a311e61a5426c815100a2145c1794769850a1da455e859d1156120a3b4c99b047a118c3d8876883a72c5c10e8569162a26d431c89770b3a074c58b821d0ad2198c49489a30e2a25844a2895d13aa28bc2a987aa83a70a1424188b511ae12f4389884f03a625244a58a2e8f6719ec37947b1874625144ea45178a2e21aa223c59d05d5074e4b881fb16122c4458a84f1136a18e44ea85d315a2074c2238aa08f57281c29c476991ae081c33389a48e97241c4d246d5962e038c0b98385161a15a42288b148d9721ec3b4467383ca2cd40f146439202278a30dce8b13f90fe62cc83f88bef21242dc45e3961209ec0d489ec81c7038c58b4449815a11222c8c9df0b21126e2598005108208220b2cce50292338a0b0c161130e0592248c43d0f55038e0718b0d093612442cc83850fb5126e586821d01c6126c2b2892911e22c1a2d4c849119514fe29f8b148a8b03cc3d8453f890e2d74240403581ba00d2267c9ab139e) (q (ReplayFast.packedGroup 6 0x16c447e48798f7e2312327c66906cd0a4e14986528b4b2c340518059046513d643c85a484bb09f42c384f504b91936326864f13ce39da2f6c203073217b2173c43d01560b9c44e4575861615d249cc5d305b6280249bc66913ae1f5a2a1cab10e92150a11ac2350c1923fe2c88ab503ae216a2f8caed0be123f66ae88a887672c4c08c83b2884326d433184208bb31764586461f95da235c25e85f087d708741f5416f82de05f4237429d851e0a745904199962e164c30f819891e72c5c2b2845508cd097e189825e91b726d405f48cf9b6237120aaca9102a9218635289a3123a235a12cc65f04b22fc43a1482791421a923dace6b0af623f21e5cb130ec6021202cc05900d20f2a3d7cd671ad21ebc3da8b2290132ad446747f7809201f234fcaed13dd08de4da86390d3d01fe5768768806f00dc03f8939046d1da608889b5116a0a0c3a54765961a15a41ce437786ee0dcc46d8b128d5721bc29044e7935e1d2a0f2c2c70a6a2c4c48c84e68107066458b407f80fe020c0f2413b827623b22b3cb170ace0b1a354c8ab11fd1a964d08bf1133d1a7606a8b148cf320e436a404f9b1e2422011cb1316220b5c5ca8023009e013602683b081ab035433c8b17140e1fdc22d8aaf106119e633c8b0701ba035406c8891162d19e6576865b1615080658484f10401185e4cb8581105108061008b088be31d245588a7284031aa410083b700921b42297c601104d0f8e4e283e286131da458b42df952224da12fc4dd0ec90966450866c81ab2c5c06a8b1304ce097c12c8b0c859316fc26e8a7a84c72c4420f804b0c2d09662a583730ad215020bcc69d02f1077e1ba875b03bd035606a8b0c84a7137404284d481ab097c1318b1704b2094c06a8b070612099c576838d0b6d0b0616482de81ab099c58680d504be272a075c8f301d62c4206acb0d01aa099c57689b504be19e41c688db0bde22d445982c115da097c133838d11b626d433c86ab0b6a2c2a160cb0b10221b5c4ba880b0d4a0b04430430186b2363c2d3830b0a5e202458585f106020cb441480050411035606a80c7160e06ae57688ab0f95059e0b381aa864302b40558b07105619dc19047e59ad2359c6db8db9065a1f942ac497d96220b5c19a417b961a05ec43543e19ce61fac1f08e8080070cb400143d186e60edc1e849539122080c1cc8525859a14920b8cb070c0205c24a8c57112ed10ee377881b0c722edc21d400390522c340018997045110de14e8505086d126e52a849a83e3280c0f84937914224da4a7cb170ae214f410e8b0c926f1cf45768286922324dc15d8911116a0a1a49bca03116629f2488c2bb097a25ca2e1c733156225ca2c7cb090e661cfc2e1409b85360d1a045c08b0136171a283c43f0b1d13ee27d8507164123fe57686be88ff2c5c2a5845508fd22fe42482b48f871f0c25248158b7e0a1c26e8b148efb2abc53943e18fd60f8447f8e7e8e8f0bbc21e83d08e5f1b640f440d381a62c221d7cb130cd226d44088639075e16d234ec69d13ca18ee1ba8b1083fb2c240b581fd0c750d663be83591611173e39782c50b9e25f237ccb09008601ea360c6030c021be4094426b9042204413546a3886a1e9217dc2fb1ace032c1548d431a822da46b44427962626dc21344e1962a1384550464981de1b02180c30106570cac35144c3926e2c5a244c90f0985064607a819081db03b4244464388b6281c55884968c5f2ad44dc44198e8e106226cc4d916250e8606a83a0891b042440a41f1922207c2163cb17091a14d2061c3810185033618782c681130e2c11380cd0111165e14f85968c5303c4324452f930e190a067c21d019d006600e8019041103ae34c882101d512be2978b0688a312bc589440188022c5c2b4845116291706314862e875f02dc4ee407380e625420c8cb0905762a442e04121832204820bac8bf075e22f40ba4303929e254c181498f8c661a722e0c6fd0b81122655784889317011c19947cb8cee0ba64ef8110851b2abc33e8830850f1f2c53b4095850e025414640c3811a030a095cb07087a04aa163c2e9058d07de58b838508a107660ec81f711c91cae39e872a92f3247436a4921955e23e64558902913b005c00883990ad20f121f2c39b086a2682059cb0701c210d41c28b0d053624841f280ab005e02cc03c82288a6f167429b44ab940a2ac4255433596220d8419a46c993761b221e4c87d10f60f2209ecb07027a10c4097487390fa1f621fecedd092500b6019802d02550fa605b83fc84170fa410547cf8f9e2c5201cc063007120be5838b0d01560a9c2b187de8d831c4c360447f88fe2c5a3eac5690fb10fbe2ce83ef0f972fdc53a46959622225c2dd4067904209ec34a405380ce014c1e54767940e2ac4481474391421f52383c27b113908b638a822c8daf18e44da86988d67275c455887b11c51a8e18586311aba22a4404467396121cbc3a1459f8f76167a31ecda50f9507a60f48f5e8c7719cc58443418682174a317c63d0b3d082610485b11611165e05686b30251158e58681770b2d1426055851489fb1b4403d89c887bb0edc1d9432987960e6c471432596120edc1008990864713943b340d381a62c5c22d8b1481a72c5c069831316160c9458883dd15da22dc4d883230bde1584586432381a60c8c1948919161a18ec2ca447f8ace) (ReplayFast.packedGroup 6 0x203c33940078aea1bfc4d68e6b0946047400345f7961a087458380b3053610d42d2456b9cc215aa03bc9190a6901d603b807503c5179630884111349161629286ff110a1ffa152c56d0549140e4b7886c88f70c2c47e8d428423355430d41038f0218344f38e7280a301442ca8b1681ff2c1c055802e80a3014410e8b1681a72c1c02e82d880a32c2c34889c116262c5c34d845b071a15a41d1869d0fb614f41c4838b0f82034c583847100a22c2c58b845b0fb61a6c3dd87b90ff6235c07b4051875e01444208b1080a3116c18984dd04be17ac57686bb00a211ec2f240d393822c4c58b845b0d361d241c685690d3a10f4055829b045a03fc3f987fb0b0a2ac406986c10f1d03fe58589c116262c5c22d87db07120e2c2b4869b071a0e8c1d785f7161203fc57686d281ff1a444e08b13162e116c3ed838907161f0434e85b9053602ac21e869b071a04a424f821100ba03fc08181b702ce2104281469b93822c4c22d838d0ad22c2c1d1869d0cee1fd43fc8b07059e0ebc21e80ab0536213c04d822d1612180c475409596221de419c408f80be023c04a469796220d6c1698338812b025404944c9845e1cfc2f081530dc6172a069c0d30e2d0f8e58884c907c6081a348cb170ad207da347c9bb13fd18ee10e89c08bd7165422d84d4852305b458a854b0521126e2f5863a818b28c424d80c486170c2c4548889122615d233acd8f0ade369437f466d92ee2c52330c5530a31195645487710501193658382a70fc50bbe2b282ef0921153e16e88170a9d19262d7873e8c8b15343df42d18aea1bfa004c43f0011018603082d0890312145bc84808c6322b404087d2855f242c1578aa28c4b22ac36644c7960e19dc2634281850222a44448913120d186e2038d5d111223f46a189068c2f2c246a085b10c49109e3228426857b14bc2a686470f7e0af20d8c4070361183674788f08c0b3a3c48045a99d1e19522d3c8a50c99160e4528e788b032254326457f912a39e22b7cdc30c190bee17d8d9a8abf0bec6ce400b85f6002a065c0cb1b3515360658d9c8a5f032c005435986b2160a292c3590b4d141e1ac8d9886170c2c2bf4457861618c2140c2810afd0cae0838456809f0cac02743af875e2c2a27bc3c112a5139e195890889a703d432443e387c62c420efc16d03bd10761878524854b0a94283409b81362c1a12ec41d04b907c644f81f081db03bc076419181e6064220cc89b0831032607e80c8898f14bc58344578e7e1c0c3b5442b956a216a213c647084d09b613d826c857b231415e442790f20af2212c43d042504de4578136880f0a0431841378bfa115a087c1370122043a196c32d00321edc30b43df87321a5a1eec02504050f464dd86690d4902c658882d301620ce20d2c23f13d1049e0458228824b049409340d3834a034a1cfc8b707821cac588437796220b5c3a04363950a166a171c88502ca16042aa42d596260f5416a40378a9a157c7b44021804200da167cb0700c2131a05ac2e3016a0f1a109cb0d160e02ac14d85d90fbd084658380c7053610920ccc8b7063626920bdcb1306e60f7209dc13b11c502863ee87ea80a72c1c05080531115056e4318b16802f19ec3348268801f005c0078013162e142c0cc41578fd6186c4f38604828f27342734135802a004c394411f8cd2200208ecce519c6221436e895e8193042c3d3403d82ae10444f84029805220445854037803a0b8c1e8403384260f7a014cb0d162e208410e8029035e16544654029962e2c340a8865d09ee0a6c10e882100520b3c2ce85870b1a00cc58b858d0b0e1674586821d0ad217643b2829b01ba0364130811f162e2c342b480ab0e2a0ddc2f6823d00d600f417180370cba2c5c4318882806f1fa42d2817b04522ac408e81150cba00dc32e82110fce2c4c3b486b70d721e4201bc0c91562197435b86b90d5e1e3c203874d10a200dc0f38b110b7e17ac4dd88a10cda147434d815b097903263a185a9162100f632e87d510c6220a019c4d3077e06a40d6874f00660e6c4558ab50222138c33a4033962e2c340a8865d073215a414d821d015608cc3b287150bb20ddc3f485150b4a15bc2f680c90452060c4698057028e2ac40c481350856051401e8033164219843a18b1109d60d8c45b870b084e0cda1b1c11109c62c4c1cf84c2859f02ac14d821d09060b3c08f82e706c6227233acb15137e2c4a330c6b70d721e3a2d4c3830fed0dde2c889df10fa0ddc1e2436390fa164219dc8ab127500a658b8b0d005226ec58886110536087441085a906762c5c01485a913761844347866086771c8446581a903a60f0419d83630ce91a3e00b80151622074c1e0833b06c619d655888ab0c0221ec4c14661962e16740148b0d0d1e0a6c410867515621984014868f162e2c340a886750b3a276c32e823d12f22132330c88d077e1d3c424823b097a22ac53945a9961a05444dd8b1102e62c4c16b8b14859f1c842d44029962e2c340a8817316260a6c10e88210cc216742418721119600a442481a90e9e2ac436589730b7e2c541678b17162a22441794661962e2c340a8865d13e113de5868b1710421a443428b0b10220544330859d13e10aae58984f701090026155800889ef0b6c27b46758e9a22d433a426d835e09b22c8c8ab0b2123fe45588fe930f154c2e648fd9aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5417d85d70c42046c1938577073f1a84183844f1e950df679f82fa86a739ac328895d0b010d261a4868c860f208c34642fb90463d6215bcecb1dc10aa6764866e85473b2477042578a5e191a0e8cfa30c45046e7d181d08017110417d82a91aba15d44448d970afa23144c087811d923b7c1b888231eae36b44b38e5f1ce61fac7588ec51db6124c79f8f531eda155c239800b0c8e192c2c084950cae1a0c3508577023611dc7eb411b8c560d4c08d8f730b41046e12b890d0236274c343876f0e460a8c38482b706fa15cc7ba83071f1e156c7c2430789523e6a12bc2571f4a146c7d94257897e3ef41838fd304ae3f1a195c72707690ca64038328840f13d4103400d801a1c7206fc0df073d042e085832a875b056c1d641f5914e07d2031c0631625036e06d8b0a81f717a4586408f81f6023a12fc45304bd03ce07984d2875f100c58b40098ada00221acc48116290cfe1888358863314241e443118616141a0aac155161104ee557864081d304ec074822e836306c445442a5892a19aa13ac4f1067d08265888e55041107d64eb887511dd07a63598b14800f39ac66781f5000d047e4da811e83cb1cbc36d81e883bb2c5c1bd83cc83b323940ec81dc80b70154180405380b6014c58b845b162904f64728be711d10186053806080b72c540298b17161a18ec3488b1303562c5c10e80530b2a035431d87db071a1a445898569074622ac18881bb053209d413c885d0a8e0e2c5048b07015604f427d82a509b617ac11081b70632016c0f28b1084832c44548824086230ebc33487fb01ed0a2600586471b1e0bea120cb1113621a52104ce5f0f6907961cd81e483ef015412041f5894603244cb836480ff0e6c219811080b310cc18887a480ab33943718ce280a72c34029805515da01fa02ac053161a01645768b07018e2c3405580530e7a2abc58b821d053215a458a81f7115620c414684e30c9e280c58981110736016c02a405995da1cf458b821d0ad2016458a859911560a34271864f01de2c4a03fc73d162e08742b48b1503ee06ac2718b1280a72c3458b821d0ad22c540fb8aed11560114029844b03561b2c5884053962e15a410e81f715da1ef44bb82551156193c55781f5160e19a44558aed01aa2c240d089b50a5a01fc1f287530512083449a805307e213f20facb130e92138a02ccb170f7a25dc58a40558ad206ac0888b07073602ac110856303ea08cc1cc805500b2082411443e19b4a39ac75e819d0dfe397c1f08e730c0a3b24307445f8e92117a267cce519c6059437185a281df18e44da80ef0a590c9658481a104f60c921e4ce6b04460f42051c0a307b2201a15cc2b916210ca61e48328876b0ed4474839b12b512ce45584ce886b067c1cc40a19cc239cc05044018476235a064cdb9019236da1e8c78112ba040a192cb1306e6107c02584f10d5e006c192426386e23e8c280421f9622012c20f82d704c62e044f440db8fc21c0c29140458cd22c341e88933162e036c10f878b0c06011410e89cb162901164e28639102206ac34f88410d360e6c0fa804487a3036c10f878b162a2c5c2008599138a06ac34f83d1160e0e6c06a86b71269100606d821f155e226410e840113962c52200c8410cca0e321e8c8a10db1087e10f8b1685e312cc33a421f87a22c4c178821f161a270458a42f1962a100417883d101b62c342b4821f1626149c50389bc88030f445868569043e2c4c1b9897716290f463c5878512610d9e0ab8eb0868f357432a42a795da0f420cecda5086904fe43d8aaf1472067417040db8f0a2c34334813f1022180c06d81130bfa2c1c1538347160e2c3458b85991622038420086a2868f2c4c31c834706cd036e5768b0d162e19a409f878b1022180c40589750532000430080da827f04fc58b45ff8736277c396413f8bfe1b344ef8b0711ba0e6c3c58603161a193409f81130db319a4576869b0a591b362ff8669136a1a7a2ffcb0d0bfe165458983730bfe129c58a45ff8f1622ac57687490d7e17fc4988a0312e91b2e58481a116262bb433487bd007a1abc4bb82550401138e4558aaf09c626fa35dcb1316221abc4be83b68d371ee43a889308773160c1dc430d955e0c322efc7eb0c09145e58b854b0a2d0f4645083d086370c6c34d406385ae152c031458396222c542788b130a960b5c19a80630c610236589841f011a0ec2284c2230bbd0cb64b3832d0ce9040e72f8102886b1c7c28440db960e10d4586822101b61cb2127ca47049d040e2c181028d730e6c21a883a8d6f044c09f464f955e215a09fc9b50cd2204409f811e86eb012c1ba864e8d67118c3e746af96260b5c2a583b887632c4c16b854b07611a6e45b8aaf14e50c0666782811b1e365c6d68b0b160e0c0440c860d82ca09022f4c21d00f1121e58a8891090d0fde2f483f70669153e503874f099a29ca1f8c4f10b7e0fc458840f18b7e137c28e40ef81de03c42a744038b26100a09fc13f046d07a636c84a10dc207a22efc7810eda1832284cdad0ce9027e5838b0d013e1a6a1a3cb07086a0d1a19fc2d7067d13fe55786b2841b0e6c4ef89d710061452104c1ab09fe0444583839b0a1100ce6b38d69041a00cc10443f7916e18441fb899e8aff397c2bf43cd8a96177a1e3c3c717160f3234dc925093d19ce22d8526836706cc583461b9612) (ReplayFast.packedGroup 6 0x14458a8b0d0b32272a028c351122a245c14a8051069900b658880f5138a2c2c31c802d1612206c0d1818707c500b658680f5162200b403f890f01a6165445085450ef607c2069c999160e0964241407f805a2c3458880f502a20d84583402d961a2c2c07a8639162215a423f88a1162a034c37780f700fe00b458880f508fe16542cc81f8805b2c1c14d80ab0bb2169428a822901fe015c016826104a204c401d86d081a716642ca88a10a8a15a44e2865f0cba199c58384bd053602ac21e85d901e211ec4238319005e034c04f8853097608a426180b50f9d11fe5868b11114211cc58a447b8a8a15a4503853303f2211c58388730c5111de32f865d059d11ce2b4897707160e2407b884907fd11760d784df010a17aa0f8c1f1050a0d321f1c3e31621111626085cc87c72c240c885e715220f8a211cce519c6221436e87fe81eb2c3407a8b1313822c521e9cdad04690a1e14e8653164103d658880f516122a4439988a1050d0b66316844481eb03d4586856916262c542a58f37162211cc4508ee706e611746e68f731caa32e422b8499137e11042c6814308c611845588d430a9e0c2c2a682570f920b6458888a11376108a16ccb07087a0a6c3ec888d06d621fc16c436b962623cc7a583731d7a3734754829b0fd222341df83d307ae09dc256836b0ca21efc24a82bb918a0aea239c599162a272c58640f588e62c444dd88a10d4a198c33384bd108e03d433c4473962a1a44586445d96262c4458a89bd140e26fc586400b9e82002a229c88d0e1d110e57687bc82772a4409d42f58172293c17a42cd859a117412942f585ea02e2104c4b9096a12c447d406d841201b21e8caaf1522244215dc981057507e632e81f90bf60c621b0c65d09110c5e4ed83f085772c4c75483db062d0a06450874306c220ec331891b0575039e1408d97197236b44b3856f0192039a1dac4f700c32c1c15080d900c10ebe06e80d286b7032c12b433d9622137418982d306b60cf21a8c66903f10c6655888a10a8a245418c434d897a16aa18cc4bd11bd050e3998360825b050c0968228856f18fc23742a3960e015c0a4812a82530d441a6812882872c1c0a188d88347198c0d141b59aaa0a8a046cd5519722c246a18575036901b679b8b1516263a9c18c8eb105523b1434182b706e201b44e187c70d423b44769861903a225fc0468326864b243c36a42df921e26d40b9874b160e19ec24141b58dfe1d5c0da42d19cd623144c083d10f02259c064836485472c246a085b105a102860508eb083fb333c5838cb90e320a8c7628eb10142133c31e41b982ca18f20daccb90dfe1c94292858502121552073c5550a49039607280e70aa105ee3e383fd0c32181c3044141815612b4218884b01fe05043aa415588ae11ea00dc01b162d0116584881b02a9006e45580450b32167400d82df13be19740884045808a06d4584827b07d62c3200dc1b500362c441928b148113270c7b983b4803706e402281b5161209ec557801b07d62c3200dca0716260dcc584827b034216742ca852910aa2c5400d82d503fa05ec114847501121f4444841b9962606e42b48b0c8373119c58a41b5915601142218b0d043a1e0c0da859d05be166455789df120604445028452836b01145868299043a20d42b481b9036a0e64336403795c60eba005c0370015114e5018670888701142218b0d16260dcc5038569043a1e0c5578b15043a25dc2ce88f888872c545898b0d0ad2119a19fc33f12cd11062c385490a3110ce7b9862083830704291441391561df2199c333162110162a587b28807152c230853687e319743a143ef82b611fa1e6c6710b650eee2a583ba836b06d41128834875f26cc40e85bc86c32a4445083ee85f7154c4ea42df85be011417d85950b3222ac2ce8b07018e2dc41b081110df62c245588903140a0ebc3338282875f0bec2cc88ab0b3a2c1c0638b7110760d865868569160e08841cd89d7095e0e6441742fb808a2c1c06382a105f6110c58642fb85f606d40dc8399162a25dc2b48b0c85f7087458642df85be011458380c7054216540dd844316190b7e58a8b13008a2c1c37d8b090a962c3410e8ab1137e12645038aef11f101b679b82fa808b011415f8052808b014c16f89db0cee01b45848b13162a011410f8aed0e8601b45848b17161a184a16fcb0d0ac2011206fc37b10c9011602984ff008901b60368b0d162e165458b8b13162a0dcc253408d82361e6441f406d96262c5c1b98b15162601b416f8b11083e19dc576873d162e014c3578063011a0ebc06f85bf050e22d445989750da501b639e806d162a2c4c58b805305be2c4420f83cd06c2018a1e6c73d00da2c5c0298361161a2c5c58982df1622107c576873d162a014c3578561075d037e58a8b1105ae107c2a580de875f2c5458882d7083e152c43d8aaf1156275c4768949102a0204318823f13150d8657688ab13ae0a3443240df81be18c4199c04706c20cca06fcb1105ae281c231889101be1d0218dc2810ee206c218bc6570f021a0c38c868b06e21572036cb15162601b41d78b0c80db2c4c58b837b08262c542a582df0e7a2bb458882d700c602340368b11155e22ac40a89490fdd01b645b840506360c5c143806d11990bee79f82fa84c7195c38c868304c50ed60e88f6b064e188408d42fb9e6e)) (q (ReplayFast.packedGroup 6 0x2b8c57380e70736273c46580eb03ca0f2410c80670496001a12bc59d162622ac2a28b15160e069c055821d053615a411685870b1a26d455886390b9a267c35c87610ec6224c3bd865f025e00bc25e8065013208a4422820d05ca11e4299852b041214fa125c8c91cad08663d7897b0495001e7358cb91a860c2c6e68d550aea067439c8b0716262c345848b17090606c475e8ea708ae153412b8645118a091415480ab01ba0a6c3908da5005a00640fe800706ce0dc43058609065e0ff41a481d1064e046c15d837d08163cd47a5821905d90c6e76287c70621028673580a086232c5479b831086332c240bd8b07162e0544586430d8c020fe4116879482f70c3458b40f99d4e2c4c3e380f91cd605ea0ecc87103b10c361868b0c86230df41cf81d1064e0b7608d82bb05ba113c7a58734861b2c4c186859d0b3219744da89f0820f14c45d482c481133d2c07e810709423cdc044430d8cba0c3458989b5043a15a458a897702b60fea186c69116290c1624e83a282df2c2c319816f0a450c0624d8338809f0ac4046819d009e37340298d5485e30a7c41586f282af177c4ae815681131a2c04442ef8cba040c75489b513e10a062ce828085bf0844203834685bb3db421942bb9ed610ca0e8cf7303a10aa624a82a8852b258432b42678b52195a0abc1570c0903060608b0c825b04b458342638f2e2c5a12fc405162d096619e899c80ab165402a40518cd20142072cb5701c9004e2208b16801b004c00642198432203201bca8f006d09161a28352846b23142138352840716742cc811083f32c2439987310bb61e243b985d502da1c120fbcb15006a13c40f48202810b0ea404241f5839e0fda0f8cb1505ae152c27881e9006a0e5a0f7c27711a9073e4dd882680db2c4c487856509ee0e64036853912da261a02ac46500a90736177803509ed01fe6c78cb91a860c2c6cb8b0900fe2c2a0dfc81b0a7617e40a980b70dfa07d43d541b99cae19620d8c0e10cbe22ac46d41a78b3a166419241a38dbe172a091c2dd024506465898639058610241d541878f82097a0b2c7ab030d00765868cb908ae19140c881650119000e6d28b0d119e064400e80028323369465c84570c8a233c0fb81b0830f176c37641218f3e1e8c324408d8636055202ac313064500b60168b17043a2c3200ccccf011a35546a18b091972006402a812082ff0ebc583410b8bce206c5488733021500666a18ccf1972355404680190489040675e83db0e3100b60168b1681cf369465c8d430616365c6d68b0d1612259c11a80e705620404306405b999e369465c85751b1e1bfc586805b09cd00666678b07003206e203fccb900fd0506583829b028101fe03f842305e105d66d28cb9061633344c6831107a504c60df8522818310f42ec852080a3197c32e8922805b00b45768050817f2c4c182844480db1594053874680a300b42ce8051162a116c1848051162a116c5888b0d00da2c24585802d0b3a2c4c37783ff038607140db406d805a16740288b1508b60c24585802d0b3a01440d78b0d07fe2c4458a88a11376297c3738a6314d201b424180dd02a2116c465827d10420e344d2839b01ea06bc1ff8b130dae18e43bb86ef08b60e3426f89bb015615a40db891f074611640b4816710b20f2c2e681e30012082c0c283c7045e21f40cd406d96222c54028845b160e00b42ce8b0d01821f6a028cb0b1622014458481911036179c54889bb089a0b640f781cd0c5d0146016859d00a201b458a89d7161a054424182df01ba036458983730a2d01b6016859d162a2c34036854b093101b65868b1516222c1c32e89bb00a222645898691017d01467b98dcd005a16745858e55162232e422b8ebd026226ec5718ae702ea0e141b980c107120e2c7738b131d4e333c42486391e6e232c4108d8f01960d6c3e480511aaa05543df88c50b0212545868da50eca0a6c05583ff08a61bbc05b86d702fe350c04681e51e960c04081806d04c60a8c2d14051844201420bacb15005a16744bb8569161904c6016859d16222c1c0608b1512ee15a45864121935a1f941aa40f5962618e42b487b080ff0bc42d887e51a860cfa016cb11161601fc07a89bb0cd2225c175885f161a15a455a8749005a048420c86bf12922c540e789bf07da25d4098402d81ea00b4588807f0cd21f5c1cd893710be2c2c586856906420f1443e8121156a225c334881108be17d40ba813d04ce1b02098cb130aa6069a090cb1512ee165207ac599162a272c586407f80fe2c54585812108b6165418480f516250486588807f1612179c585881b13760b641e840f59612206c58885e713760b6431c818707c5034e42e8959129a261a03fc07f16222c542ca889908e62c3203fc02d162a2c4403f80d3064a1b544bc89d71626228c48d895712aa23cc55784ff097a0c340908a2e81a700b4588889900fe112c5838ee71ee62c5479b8dcd0af639ac72a8cb908ae3af4069858d0b0e03d44798f4b155e0fd46a1830b0a9a095c3e4865101e23aa45868495053626fc23084630a9e22341b58131077d03c60f788990a8a03c2098c43104ee1efc25682ba81eb01fc5888899162615140f780f1869a12f4358828481a72c4444c8b1508e62c3203fcb150d222c32036ce6b00d9014644682a10de500b658880f5161600b42ee8b0d162a) (q (ReplayFast.packedGroup 6 0x3040248057005e04ac06c888d00762124038806b058e09440f3400d962e00b404b865d00062c24586821d04ba0dcc2b480a30132163401880ab0fb203ec0608029087a00d440f83830092015c3f3807d022a1b3c0a2890509d6027c4f28b15052e0034340409f86961aaa018c0990b322bbc00180970f0e350c5848dcd199a05d401888a1089502363e38033811a2c52018ccb908ae055415e8645118a169c2cc8ee70b1a2bbc1b98b0d0ad2028c0168b0904ba08742c5865d0f0e0f6c75e8d431aaa369472b857f05de0a540808371065e2c54233807308c6010c054880707aa00cc1aa856b1e6e00c43e38ec50c4e3aa44da89f080872c2427882d70d0221241e0804308921a5c437835d06be0e0c37c8075049a08e204cc00306e62c3410e856912ee2c5204bc65d16122c34001802d0b2223fc455860113be21dc2158b17043a0dcc2b4809715de16644498203007a112c58a82d708ce13c42a580630572281c3628229108a091c2ec815d1025025e5868003043a0dcc2b48977162902560a8865d160d024e58386c7056d023679b803081132bbc2cc852c80e711841c4841c80db2bbc1108569043a25dc1c58389111a1f0a030c65d0c69001e3488b148007000c58b8b13034e2c5c003821d1619001e03080031626243c4da8b17161a001c5038a0514061eac07a874a80b7016c589406583960754465405f962618e42b8894107462752012cb13121e00dc4da881b0e6618e43d085e10a7604940a985cb0dc2009416c86fd017e235c57389d9134d001e0bd8b07161a0a6c00380031626243c4da8b1710361ccc55886390362120c0df80651b9a32e422b8b0d00062c5c0bd8b07162606c42418617057a001c3998ab112e62a4472b8645118a160443d8639136a06fc02f8d4100c2243c36a8ae70536275c54285bf1b4a3b9c79b8b15006e162440d85b1199e3a9c016857112a22b6440282b1033a040c152868300da162c04f838300e6032404486270ad626b46c78524811315c458985890c7213bc1b88089060a252c4ea40739626243c4da8b0701560e4424f81290ba6132c16d83010d2501b65838b0d053639ac31287390c06249c281862709de0dc418887c71d8a219c396406580ca02ac1d58569045a0c14170406595621c0c388813f0ad21d74182813080c32c543488b0c80bf2c34055856901f5016e1d58391127100962f0812502a6068a001cb17000616740038b13136a1ccc01280030b32167458989b50cc6245c17540258826281450181650979007640d87030eb623dc117400382f6001c583802d1e6e2c5475e87330b62333c5588ea71626373465c8457161a369410e829b0ad21a442ec89771dce0e241c58d8f0196000c00e83a3140e118c448897313362234229817f1522350430b87c3004a39ac11a8e570dea3554396892705a2016c1de8503055207f439c8ed10d06017a001ccb908ae05ec5838007162a2c3410e829b0ad202ac11989770716363c065815b0d223b9c2ec87651b4a3cdc58989b51d7a206c2d88ccf0c723a9c6e685cd03d6036c2aa81db0006023446282bd0dea00540308b0d1972013c4b38d411052014405b40618b4e11a43418061087a05fc2f6806f002e0fa444340618e6600b473583c910660d9438c84bd06e204ec0dc831080bf0dc4313831a802b26d433183e90841001e584802d162a13c4589817b160e2c5c00389b5006a18e40398065012a005414d8b0c802b0054589890f0c7208f423181690132251449c89d4802b0e6427b806d002a018406c80a70b8e1eb402f8092812b2c4c4878b170c72025437987210cbe0384448874b10ba251417d4093961a1d942b487150a3e062404b8092813316642ce8893088e20f2036c45500d9025614d8b0c80e7089411384f680d321f41e34065800e05ec583843d162a2c5c5848b13005a2c3410e829b02a215a405582e70bb2019403489190b4a1454114802f009209441308217111901a60168b1716122c542788b07161a0a6c0558569043a01a4116803515622c4c03985530b0e16342ce8b0d043a2c1c14d8569015608cc2ec843d162a26d445582eb112615143bd865f11c212f449a872d005e027c51a809906ae08241148491016a121a039cb0d043a2c1c14d8569015608cc2ec82571611019658b8b0d0ad205ec583821d000e02ac14d843d161200b458a84f1162626d431c805112ee01940ad81a900e605a446580cf123e28241d180eb104209f403382db0b9a0a8c05b849b1192038c3538009078e0d2c04a4069961a02ac14d851103990196173899a80630df41cf81d105ba0cc2003c31911562c4c4da8b17161205ec5838ab10c7200b4586821d0536001c2ce80f10a8a15a405585d904662c542788065160e069c05585690b3a0a6c45589b5156200b448c89150eea211c1948a0500d21eac10183e5041a08a4017825104c200c2032c4b3133e1ae43bd82570cbe12f456886c1025e104c53e884500ca1d3c43b836d04e607fc09e882109c2054c11f82ae800f05ec5838b0d05362c5c10e8b091626120c39080dd0ad2001c4b583a2800f2c5c0bd8b07161a08745898b0909061d942b480dd05361c8418c80511b9a32e46a1830b08ae191446288ab136a3b9c66786391d4e00b458a84f112ee22440ad8399086a03dc6c7891f0b9a1d2c0f581a900d6) (ReplayFast.packedGroup 6 0x3b143e3830706fa0262001c023162e001c0a18b0d162a00ac001400780622c340038b170046003414c80031612054458a819f00662bbc03f403389061c8406e82628063008c4dd8007162e000c58389db006210ec3af829700660a040018b0d162e2c542a5821d093100ce58b802d08220dec1d88b1480632c1c0118007161a2c5c10e800d00062c24018831715de2c542a584988063068410e8599094a039458a4023806200b458a8b17004600340198048807722dc40a4033800e2c5c0198aef0b32010c01d4049961a0a64110817f076900c60038b17006616645838aef007625e401881370979010e4bc8137097a248201dc003000e2c5c019859916122c54577803a80672c3458b821d00062c542a5849880472c34001802300662bbc01e4033961a2c5c10e8003162a152c24c402b962e08742a584988047001c58b802315de16640144023801a2c240d088ab161a001c58b821d000600b402883eb094a208458a82d709e2067c0728093125a008c30880330d4a2c1c046848a8047152c011802b072e01341314023804618743f8403381da21ec4eb88ab155e00b430885e50dca056c48e83ad12a204fc0744007962e2c342b4800306e608740038aef12ee2c52003c00d161a15a4001821d005a01240198b150086001c450844a809300b4001800d161a15a400388a1155e2c5400c841306762304348844b160e02ac3c2832a800f2c5c5868003043a0dcc2b4800715de25dc58a400780062c3401e8006808701cc1b9859900b21854421403d91562abc481802e800f2c5c0038003001a00cc1b98b0d0ad2028c0168b0904ba087423b82991156277c58a807312ee067c577858d040600f402186bb02ee0e92019cb0d160e0b3c17382211119001e58b8dcd1972115c6a1830b0c8a231472b8e6b130222ac55780071dce00345848b0d000600b410e83730ad200cc1b8810100922634055886b0bb207b40f9807d199e0ac408e85df0e72363c0734049961208146e68d8f07c100ce586821d1b9a32e422b8d43061619144628e571cd626040038ee7057a16040068b09040a000c1ed8ebd005a00cc0c08221009e395c00380331612277c32e800d161a08742b485d9044200b4001825d06e622ac00381a100920034586811100da2c52024cb1505ae25dc4df8aef0b1a118401e888d0d5e07bc1db811900920da44f4404f999e025c1bc8267052a1ce408e804e80fb00b44ef860107ce19fc194887d07b20edc49e823f0092045c03e40979e9600b4584825d0ad20dcc10e81a1162a25dc4df858d08c222340f781410d16074404b811b0576270c79b409983a20aec08d809680673b9c583803313be1974586856900060dcc10e88ab040625dc58a40339b9a32e422b8d43061619144628e6b1302000c1ed8ebd057a16040068b09040a2c1c3c38ccd009e1ce413383790cba00b412e8b0d0ad20dcc10e81a11d522c544bb8aef0b1a00f401986af0f8e0f5c1008ec504ee0f3a04bc32715de0cc2003cb0d000d024e22a8566811b0dfc201408b811612e2010cb0d160e0a6c21e80ff161a2c1c14d817f004101c6208807080af077458a400d961a000c0068aef162e08741b985690cd90036006873300062c3458a8019082500be58a8019940e2c5c10e89be801b2c34001802d1612003458b8019160e0a6c0a8802f00fe2bbc241872101ba2c5416b84f111220bca017cb0d00322c1c14d8b171612000c0168b1505ae13c40178aef09061c8406e889105e500be0068b1700062c54584802d09e20b5c5868019160e0544014802f140a280c3d5805703ea0cd45f88070805f003458b8b09005a2c5427880030a960b5c0f48b0d00322c1c0a8802905362ac43e2805710de0cd445b830f078229cc44680a50e8a00bc41c83f280ff228401681cf0cc6199c1a684bd0e8a1474463820680e318444304057961200645838003001a2c3458b8151162a00b40148035004100ee014802d09e222ac4eb803112f2281450184bd050a1eac43080bd0c220d0a014c4ff006225e420b4019961a003458b821d1612000c01681d300520a6c0a88035162a006418b88a10d1e2bbc0ad872104bd0066584802d162a00340e98029006a2c3458b829b043a000c00c8aef0e42097c0f84019962a00345848b0d162e00a40a8817303a6276c32e8003005a00645038a0510c207c402b4019961a2c240068b17005205444ed8ab10f8a00ec45b883b003229ca02bc6110b061aba01dc0031612003458b8029162a074c01684f1006a21bc010cb0d043a0dcc2b480ab087a1764340802101b2049a014c00d13b619745868b17043a2c245588003012600a458a803b062e17ec45086c90d1e2bbc5718ae71072056c1f78a050e261d144a88971037a12ac37882f517520c0a01dc54b043a00ec5778498807705cc0e9865d005a00f41b980310d5e281c2c140318f8a104c3a2867880532c343488b1480331d1441c400d962e2c340068b0701560a6c667800307b63af46aa8cb91a8615d45848dcd08ae055432288c505122ac46d2802d043a0dcc2b48151045a3b9c0148e6b048a22ac58a897711e6119c5778a0708c611844a487c50a3e1d140c482f71b1e01fc386801904461ae4361828304ce055c754810101420dc4762832f011900a65838b0d043a1d942b4837301560a6c584843d05ce)))) (q (q (ReplayFast.packedGroup 6 0x180c00781b1053606ca018c325136a243c4eb81bf14be2c54161819108b60e442a9894f161a258c10e80d280532c4c00780090362000c2ca81af057e1c3c586401583a60022007cb15160e00360048b13161a1a440b9400b80060b340164009962e002410e8b0c8013000c585800900a6002c006821d161900360018b150b2a116c1848b0b00122c54001859503762c1c4ef865d161a2c4c4da800308b600b42b4838d074606643b18252801716540dd8b0d094a0a642b4822101ba00c41ef400980061654016800300120c4c58685691616087458a845b0ce62c4c4da83a3071a1d8c12981c5038606da004cb0d000608740048b1508b6003a004cab100121ccc5868569006602ac10e829b045a22c411985d90eca20cc7358d8f197205546d286f51616206c2d88d551d7a000c0168dcd00162c3410e8ab10e6615a4585881b000600b42728051001a019424180ab0536036406e8233045a142c45882ff162626d431c86d7071a0e8c2e680db032d0036558873310362c1c08388ff0172277c23780ad061a1cfc3ac898e801735040da856f00522c5479b84dd0ce62c4c75389b50c720e8c1c680db0ec617340b181eb05c60d940ed80151b72148c1178061097a26b40b686fd0486333c05980a108fa00347738ec5091e395c07c82fd1e96002a019c21d15621ccc2b48b0b1036000c0168b07020e197447f80b913be11bc36b80ad16260c3414883730e7e19840b7402988d611b42668452801300245898b0d000618ec58a400980122c2c4da8b0d0ad22c2410e802906e6246458a80030b2a00b4189845b08ba0e8c3b1402996122c2c5868009000600b427289b50c720c4c014845b162900a610e8b09035e16542b4892909aa0e342a0808505550026001859500122c2c31c802d161220441ba8b0d064219a455c89b50ad2000c272874911562bb422184c7043a0f9428a83c5001e11b423284cd015e0be40c5839d00ea060a007c443161a15a429a4009961a000c2ca8b09035e0ffc10e8ab9161618e44da8569005a13944558b151382116c1c683a30ec607ac2e682ab001e094c4d282eb07f60c7c29e839b14d22c1c0db854711960a6c05585d9001214440b4882100ce03ac05b849b030a078c117820b00d2066a007cb0d043a000c0d785950ad20e140a885f70b22003c3ed8519005221f4235836f108611c2015c2df0abd00a65858b130c722c1c30080030b262ac40d7821d012a020c007846b13be210c13582f1136a02740ec85128007000c5854021936a243c3a540058e8a143c4d4400380062c5c58a8b0d00562c2400287b90f76010c57688d7043a1d9c4df400580062c3402b8b0700562c240028a05162e08742e287150ec900160198b17162a01342a5802d05ae000c0158b090e7a20444f98aed0cd2001448e883911ae07e2002c00300721a7402b8b0d00520b3c586802b00062c2458a804d0e7a2bb4558805d000600cc0158b0900722c340148b15005a013416b8b170a96015c02d86110e7a20444f98669160e008414f869d043a235c316859f0b8202b424f806d0d121b8c0a4810d045e00141b98b0d005a018c11486ad00f101b645b8b15005a013416b8003161a19a440881790032150a02ec01914e5016e5588b070e7a20444f9829f15da1a7458b8b0d0cd2087458a802d0d4a218446b839b047618b42cf85c10d3202dc0568597025e180c02e814b029a14c4448822f000a04b4040807909d213b437440578006204457686690f3500860198b17162a0134001869d007200a40b98020809b000c0158b090e7a20444f9803315da1a7401c80290cd22c4c31c811f136a243c36b838702e600dc2f085db106e051c0e3839b13b22c1c05f8aa506c62a1450284bd0246170405685970e36180c29887a31102093c117404380062c4c08f85db0c3d00e6001802b16121cf45868b170b320132015c0030e92000c03f802900721ee43dd8b15005a13c40198b1700062bb433488d70d4a26d4589854b05ae07a4558861f129208c41cb802a80732c3403f803300062bb434e80290cd2073c58b821d162a00b42788ab10cb62c1c01a804305ae07c401c8a0501e61c4c42b816d116e0bfc1a7847d10de015a01cc02d0052000c576865b160e00cc58b804303e22c542a582d7006a2ac440889f3053e1a7433481cf09e201f40158081116e235c036823b0c5a00e40fb817900e20b041cd812c808700a4016800315da196c5838035102227cc412882d15620a7c019869d0cd2073c58a84f1162e2c4c31c89b5121e02dc3528147116e01b4123816b0756016c2608a0708aa01f4021859a8053000c5768029006501fe5868b170b32013203ec94908022242026c00315da00cc55788ab057e0134589406d805a13c433488110c7226d436b8375072a1a5c09640598cd218b448e859e80af22440458970809f03f409284c8809b252402b4049868204b2021c1fb0e2625c2019cb1700062c340198043161a1a4458a40438006014c58685690cd22bb4408821d0e922ac40168639023e1b5c24d88ab125e20544a4885714ee03dc088838d0a720224077839b04b60954132855302262c242d281e103be16b429187f302fa15643c94033962622ac2f8802e8063089c06c826880571a940e789b50c220ee2011c29b02fd003637786b10f55001e4d683710142) (q (ReplayFast.packedGroup 6 0x25242a28024800f373400d8ccf0422101c15e8d5500561efc4628013162e005c1a9800d156a22ac586821d160e1d9438a80ab018e3af479b8b151b4a3a9c5898ee707920aa4341802904f609fc13c8105161235046c78935026616c439988b1120e0e6c21f86030dfe05043ca862511ce1e740eb818d10521c640034029801a2c5c55a88ab161a0874583829b0eca031c589877f077e00843a7806f14e625242a28025046212f2005cda5161a35545848d410016241c19640258c7226d458b8b0d0ad22c1c10e80c70732130c10985530d720f9448a86670d0a1eac0c781950f99005e5868569043a2c1c2ec80ab05361d940638b15087a00b424f80170272118c037806b017613441ac4017960e2c342b4821d00460e64016400d962e003422d8b14801b2c5c2ca800d038a070c1cc87db1619003658a8013002e0c4c0068b170b2a137426b85eb0a0a2c3410e8a0910ba20d42a3828f053a282c20d842f0af20cdc35e8047036e059c12c878d029e1ea200bcb170b2a005c1b987db1619005e58a8b170b2a004c00b8b090bc62c3410e826d01a206da00bc01b16262c5c2ca8b0d043a15a43ed838d07460e241c587c1106a0a7c14d8b0713be18044558733156a164440481590c6e05c414581610ba2064c0e48946801b22840068b13161a2c5400ac63b162d003658a8b170b2a004c586821d004a00cc58b859508b62c3410e838d002a006c006802914de298c08385690746005a019cb090bc606bc039886880532c5c2ca845b043a2c1c063870f038a070c0db4025962e165422d8b0d043a0e3400a89b10026006c1d0826d161200943008ae315ce23fc2158a6314de297c00688bb118623d427c84510b5e163a012cb170b2a116c586821d071a26c41d08b070e1e07140e181b6802b2c5c22d89b10b2a2c3410e838d0bde035c583870f038a070c0db4013962a2c5c586821d00520354588802500262c4c00a8569006322843e58b07081e1afc4d8867d10be0f9410940259622228458a8b17161a08742ca80291622004c58989b1002a006c22d838d0bde267c58387ed0fea1ff43fc884f1612186c5898b170b2a087422d838d162226c42b483a30d6a16ec01285c880532c5c0148b14805b2c1c063802c805300a45888015002603c4589402d884a2c1a014cb0d00262c4c00a8b1108b608742b4859500ee26c44bb838907161f0441a829b160e22842f7402594b224aa009cb11004a0a9c0094025961a2c5458b8013002a2c444508029161200b40008b0713b60fc2000c27b018e0a6c06183bf0e0e1d3c00085ab140a0092016cb17043a152c2ca845b109e23441368b070cf6276c06f402991422c5c10e854b0dee190c216859511a2280c502815b06fe0e0401487c1160e0a6c41a402993b60f32012c7ab039d004e0098b11002a2c3458a8b17043a18ec26289be80272c345888015162a004c58380c70536021c58b801d0c7600441fa8707161100764c48b1680272c5c58a8b0d002a2c4431d88a1003216ac28e8745003a0dcc58a8b0d0c76005458880190b561d1445087c5130a1bdc28e85bf0e9e15a405183730a960b54584827b0ad2087404386810a4e25dc009801101a200fc3e8858d0e0e1b4403d8475051e08a410783b2803b16442158877117a19c44f84015804200745868b11002a26c458a88a115da2c5c10e856912ee056c1c58389004a042c5884025961221241d082b48043167458b401d961a2c4400a89b1162a22845778aed15c62b9c58b821d0ad225dc0ad838b06e60e241d086eb117e2c241208643021218dc1d187370242011200bc9b10c7219742f3881b03d602e411b401596262bbc5868b15162e152c10a400f962e1bcc45f821b070208ac4bb400d8c762c5a005c2111aaa2c246a085b1120e17ca004c0c70cf60ba45834003962e000c58a80090c762c32004cb17161a0874007800b0542000c0dd859500122c4c00b89d700422c4c00482bf0851002e5868b0b001600340018b0910362c4c0078015136a2c5422d8595003a154c31c829b043a009410e800308b62c4c0048b0b0b2a19ec07a8020804b00940e281c309850096589800902e60ffc014839b004100765858b09162600dc004890f0e66206c5588639000627540f5819112d22a145308a5f004a269c1d5801d074e0704162400d961a2c2c00a800900162c2440d87331626003c4da80e10006165421c890f162a003401b845b156218e414d821d005207140e1838f125227540f5848d032225a44b28a8514b600c41c8801d0a46173c4fa826f005a003c07080030626223c20a8b15087203340c38135014a023c42540319612206c31c804f126900a6001845b00122c4c0168313121e094c1ff82db05a602dc02486988017003c00a8b0b001600540078b0b161a002458980e10006165401683130872243c0d789b50c72087421b84830b720a4c13e86690b6a2c5422d845d1412135c16d8779081a0a1c25b82490ba5002e58680091626243c016800300aa06bc4da83131562165431c829b043a0ffc0108b1508b61174005805f05b6174c26c84bb128624fc2558029090624bc02c88d68053000c58a845b035e00b427285950d3a0acc44682710e2a01ac4108485016e031200acab1000616545858b130c72002443d80291612206c3998031002a2c34589800909fe) (ReplayFast.packedGroup 4 0x8c007401b800e2c545868b170a960852008c31d00760cca007c00d000e2c340028b1503a6006c5834001962e2c542a582d709e207a40078b17000208740128b0713b62c541f8821e801f2c5c10e8021011a14340074001962e2ad44558b1509e2012c13d854b05ae087420f81d30e022c1c063829b021e120c13980210a9e000404081a4800b00340098007161a00a458a8ab1010e2c5c2b48373083e007400c8041000a028c18a8011062a010420f827b09e206b410f82751142125c45c4011961213cc2e14005962e0dcc10e856912ee0084043801d01a2004400c859113be180400d8921082621dc5848745000a251c383829f02bd00a65868b07162a006e58b856906e6087400d89771612008401e4025962a087c2a5803503e2000406188910a6d008e5838b1706e6087415680230039006e0638b1706e60874156829b137e1184383401791421bda005c7331156104c41985450979001e589800702e62c5c5868569000e2c5410e8b07018e1d94005802112ee1c3c1c583c3071201bc1ee809a8017001c1928b12800f001c58b8b0d0ad22c5410e8b130cba26d458b88ab13be0e4c101815b12ed00264558008800f2c5c586821d162600346e6801b160e333c0638765053622ac55a8007001609ec24183bf00421d3c03781ad14e6))) (q (ReplayFast.packedGroup 3 0xe6c2ff85e30ad202ac07f873b0062176410982290732009c058400b800a2c240008b17161a2c4c42781ab160d001e576828d059500160008b17162a001422d800116262c3458b8aed043a16541c685b6800b2c4c576800a8003001c5868b17162a152c000802104290006009800f001a001c586800500022c243998b1505ae107c58b80170022006400f809107750066009800d000e2c3400280011612005c20f8b1505ae003c00e89db00361ccc5588011162e008c45b8b15083e021c00c82c9162a152c3f783771121008e5588733162a152c16b89030ece20545018a050c6219c410180df0d5d00760038b15161a) (q (ReplayFast.packedGroup 1 0x145868007000a005458a4007805e1aa2002c00b161a00040098b1716260014584804b0e922bb410e8009035622ac1468007160e20540888b150536) (ReplayFast.packedGroup 0 0x2c2c0018001162a1a4458640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4089008008000004080002000000000000000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4089008008000004080002000000000000000008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4089008008000004080002000000000000000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 157, 175, 182, 207, 219, 228, 231, 235, 242] 0x4089008008000004080002000000000000000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
