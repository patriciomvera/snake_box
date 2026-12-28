import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f47d8bd)) (.fork (leaf 0xf21dc39837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10114b) (leaf 0xf85e925a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc05792f0)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xea1cc32863)) (.fork (leaf 0x16224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1348b8)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdcdb2362)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x14267d4f8)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xba1540e815)) (.fork (leaf 0x2022043c861) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x131832)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xcf597242)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x137e6827e)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3ac728e3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11ae2e26e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1298a2)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x10416f) (leaf 0x14d693524)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3583b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xff5f725e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758730c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13e8cc)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c578a7)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xe35bf37c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x148689288)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15587a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10a60d264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd65a5348)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1418d2)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11b806)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x122e3e272)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf05d9256)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x156ea6290)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfbdf03de)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc3d802fe)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13d84a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2bc4f88f)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x111e1c268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xda19416825)) (.fork (leaf 0x15224444809) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd2d9e33a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb355f2bc)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11ee36270)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xecdd2254)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1478de)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1322240c809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1025fd260)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xcb58f240)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134e6227c)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c678c7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11762726c)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe65c5250)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x14585a)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xa213c2684b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10ce12422)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12581a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x142854)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xbc5712e0)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x126645274)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xf45e1258)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15b6af292)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfadee25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11e88c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c651278)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e440879)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x110e1a268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x144681286)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14624c41803) (leaf 0x152874))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x105e04406)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd159b244)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x140850)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xb155b2b4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x138840)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xeadce252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12620c09803)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1005f93f0)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x120890)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x133e6027c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x115623444)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe45c1380)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14968b288)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xea1942a845)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x133836)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd85a9248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13e675282)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb956b236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124e42274)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1498e2)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x79072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12f82e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11f88e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13065927a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c5d89b)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x146685508)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1922a444809) (leaf 0x154878))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd4da2246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb5563234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1398c2)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f87d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x136e6627e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac668cb)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe75c738c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x14c691520)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xea1cc2a853)) (.fork (leaf 0x19e2bc4788b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdbdb035e)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x102169) (leaf 0x14167b4f4)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11d80a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649276)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15deb4566)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x85)) (.fork (leaf 0xfe1dc39857) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf95eb25a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc157b2f4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c8c8)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee1cc33863)) (.fork (leaf 0x16224446889) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x110619268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x142e7e4fa)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122894)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13866927e)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63cc758e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11be3026e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1468dc)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f61ec3983b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xffdf825e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc8589310)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13365f27c)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1622bc568ab)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x114e22442)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe3dc037e)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x148e8a288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x20230440841)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10ae0e264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124898)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13de74282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb8569236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x10215d) (leaf 0x13a844)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf15db256)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x157ea8290)) (leaf 0x3ec3f87c0f71e43986b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x6a054)) (.fork (leaf 0x1021e43a869) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfcdf225c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc4d82302)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f65727a)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3545a895)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13583a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145e84506)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15226444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1328b4)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123896)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb4561234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11fe38270)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xeddd4254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x15369f28e)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x102dfe260)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x121812)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13f84e)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c668cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x117e2826c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe6dc6250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14be9051e)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xde1ac2784b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10d613424)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x140e7a284)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbd5732e4)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13b846)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xf55e3258)) (leaf 0x1101c7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15d6b3294)) (leaf 0x1f63cc6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc39837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc357f23c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12d653278)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11161b268)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144e82502)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x18628c41803) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x106e06262)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd1d9c336)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x139e6c280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb255d2b8)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11de34270)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12a824)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18620c21803)) (.fork (leaf 0x102a03) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1308b0)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xca58d240)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13466127c)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3946a8c5)) (leaf 0x32c3584f09812e24843016)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1368bc)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c288)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xde19c27847)) (.fork (leaf 0x11518d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10c611266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13f677282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xba56d236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x125643484)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15a6ad292)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfedf625e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc6d8623e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13165b27a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3945a8a5)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe37a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1448d8)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc1882f)) (.fork (leaf 0x13623445883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x109e0c264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13be704de)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb6565234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121e3c272)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12b826)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2022043f861) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xce595242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13766727e)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a8d3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1378be)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x14ce92522)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23542c855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdc5b1360)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x141e7c4f6)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbf57723a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12964b276)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf75e725a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15e6b5568)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x14b866))) (.fork (.fork (leaf 0x10314b) (leaf 0xf8dea25a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc0d7a2f2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13c848)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde1ac33863)) (.fork (leaf 0x1a224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x142e7e284)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xbe15c0f817)) (.fork (leaf 0x12622c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x122814)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x137e684ce)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de3ac738e3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11b62f26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xe95cb252)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x10716f) (leaf 0x14685c)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xff5f73ec)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc7d8830e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x132e5e27c)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c5b8a7)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x114e2226a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe3dc024e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x148689510)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10a60d418)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x124818)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13d673282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb7d68236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x12363f272)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1576a7290)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x6604c)) (.fork (leaf 0x1021e43b869) (leaf 0x14c868))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc4581300)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13d8ca)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c5788f)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x111e1c436)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe05b9370)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x145e84286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15a29416825)) (.fork (leaf 0x19224444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0x132834)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x123816)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x11a804)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11f637270)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xed5d3254)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15222414809)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1025fd3f8)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xea19422825) (leaf 0x134e624c2)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c6b8c7)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe65c5388)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14be9028a)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe16c2784b)) (.fork (leaf 0x19e27c4888f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x10d613266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1428d4)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbcd722e2)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x126e46274)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xf4de2258)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14a8e4)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfb5ef25c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x110e1a432)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144e82286)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x18624c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0x109151) (leaf 0x106605262)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd1d9c244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1408d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1388c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0xeb5cf252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x15069928c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14620c11803)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x130830)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc9d8c240)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xd219422825) (leaf 0x133e604be)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13683c)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x14968b514)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0xbe15c27847)) (.fork (leaf 0x10f18d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1338b6)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd8daa248)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13ee76282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb9d6c236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x125643274)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12c828)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x159eac292)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc658523e)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x130e5a27a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17a2d4568a5)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x144858)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1622b41882d)) (.fork (leaf 0x11e23445883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10960b414)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13be70280)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb5d64234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12163b272)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xeedd63aa)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xda1341680d)) (.fork (leaf 0x2022043f879) (leaf 0x150870))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1035ff3fc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcdd94242)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x136e664ca)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac6d8cb)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13783e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x14ce9228a)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee1cc2b853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x141e7c284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11d88a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x128e4a276)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x12d8aa)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15e6b5294)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 44 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12e8ac)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11e80c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12be50278)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0x1a224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x110619430)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12689c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1438d6)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x4207c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x105e04262)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd0d9a244)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1386694d0)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xb0d5a2b2)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xea5cd252)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x14f69728c)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11620c05803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xffdf83ee)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x120810)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13365f4bc)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11562326a)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe45c124e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a512)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ae0e41a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xd7da8248)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13de744e6)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb8d6a236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149862)) (leaf 0x1161f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x73066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfcdf23e2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11f80e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12fe5827a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c5b897)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1358ba)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12789e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x146685286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19226444809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xb4d62234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x139842)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d5254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x153ea028e)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x102dfe3fa)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x121892)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c668cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe75c7250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14c69128a)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e27c4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10de14266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x14167b284)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbdd742e6)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf5de4258)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15deb4294)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5b036)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfbdf025c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc357f2fc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12de54278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3345688d)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11161b434)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x145683286)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14227c1081f)) (.fork (leaf 0x13224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x107607262)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd259d338)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a66d280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb2d5e2ba)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11e635270)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a8a4)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14785e)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12222408809)) (.fork (leaf 0x104a07) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x101dfc260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xcad8e240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1346614c0)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c678c7)) (leaf 0x110197)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x116e2626c)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe5dc4250)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c516)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2444788b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10ce12266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13f6774ec)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbbd702de)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15aeae292)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3983b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfedf63ea)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc758723e)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13e84c)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2dc578a7)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xe35bf24e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x147e88288)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13623c45883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x109e0c416)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x141852)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb6d66234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12b8a6)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1566a5290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x420740c815)) (.fork (leaf 0x2022043f841) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x103e003fe)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xced96242)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1376674cc)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728e3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11a62d26e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x129822)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x10116f) (leaf 0x14d69328a)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x20238440861)) (.fork (leaf 0x12223c46889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdcdb224a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14267d284)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbfd782ee)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xf7de825a)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x15eeb6294)) (leaf 0x2023f47d8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c271fcd8509be144c26d4e3d9b0a05640b0880f09e6136a71dc17710c205c271cc2ab054e35f271bc6511162195271ac6610cb635fa719c81108420574093816c9c6318a43d6864c9c5f0c0c1f54e2d881a1f8c4074e258d6e3892715c6eb0dca2092714c26904d635e2713cd670d36389635d8d7e9c4707b46bc4e218a76228429a4e1f893e202c05c8e1d81ce03a46be4e1b8fa61f241f34e1988160f7a70bc3df1c2b09941318d789acf205434b8d670d35384e40582d700c202c2708c80b05ae01940584e0f84b609646bc4e0d846e08f46be4e0b98ee321a6e2cdc515c538266e28ae09c0f371456f4e059b8a2b72701cdc515b536fe6df89f69c0336fc4fa4dff9b7e27ca6fecdbf13e137ee6df89ee9b5336a44f44df99b52279a6fbcda913c937d66d489e29be736a44f04dad9b5a272a6f8cdad139137be6d689c69bdb36b44e24deb9b5a270a6f4cdab12d9379e6d5896a9bcb36ac4b44de39b56259a6f0cdb7129536c66d8893a9bbf36c449c4db39b6624b26d3cdb3125536ee48e8dbb1b4e243a6eecdbb1215376e40485f29bb320142344dd79006019a6eac5ef0e91374e03b8dd185ea03626e7c53b112614e26e6c2611af1372e27585389b93360c24c86850929371e57a85f115ed371656b8d8715b1370e2c985950b2e16646bf8dc18cea19dc4124da380c20172656c813041e32b410b4d9d8f5a1d4a6cfc24f054e06ec1504dad937e36144e04da993ba277c6d2c4f709f2203c08588169b43273442989ce9b5f27e409189fa9b7f27ac6c689ec9b6b02fc4cb4dbd9b7a269c4cb8db51b7a36e46d589a71b7e25744b6897f1b7a26a44c389909b6b25c442689729b7f265c4a9884512a936f66de8dbf1b5625bc6dc89611b6a25446d889411b5e36846d28da91b5a367c6ce8c85190623426cecd9d11bd367e6cf88ec9b5b36b447b4da99b5224126d2cda5122936866d089249b5f36bc4994dbf9b5636e46db8db11b66260c4c2897112e625b44ae895f12a6253449d892d1b7e369c6d1890d121e242447e8d2111f536fe48e80cd122d36f64c389949b7736ec47c8d8111f536ee6d188fc9b57258c6c589649b7336dc6da894e9b6f36dc6dc8dab1b4e368c48f892112322434487890911fa347c47d4db99b6624ba6dbcdb1127936d66da8db31b5e24c26dacdb1127d36ce4938d89125136c649a8d83126d36be6d08dab124536866d28da1122536966d48da5120536a66d68da911e936b66d68daf190632044674daf9b3a23726d6cd9f11d536ae6d08da7122136866d28da1120136966d48da511e536a66d48dab190231fc4664dab9b3a236a6d4cd9f11d1369e6d08da311fd36866d28da111e136966d28da718fe31f44654da79b3a23626d2cd9f11cd368e6d088ef1b46369463d8c79118d36966ce88d49b47367c4714da19b42368c63e8c7b1191368e6ce88d69b4323946cfc80711c1367640188d29b370024446800a9b330024445800a9b2f0024444800a9b2b0024443800a9b27002443f800a9b230024432800a9b1f001441a80069b1b001441980069b17001441880069b13001441780069b0f000441680029b0b000441580029b07000441480029b03000441380029aff202440288209afb201c401881e9af72014404881c9af3200c403881a9aef20040054d758ffe002a6b9c709001535c6383800a9adf182c0034d6d8c12001a6b5c607000d35a630280069acf180c0034d658c02001a6b1c5ff000d35862fe80069abf17ec0034d5d8bf2001a6adc5c30015356628480069aaf141c0034d558a0a001a6a9c503000d354628080069a9f13fc0034d4d89fa001a6a5c4fb000d352625f80069a8f12f40034d458976001a6a1c4b9000d350625b80069a7f12d40034d3d8966001a69dc4b1000d34e624980029a6f12440014d35891e000a699c48d000534c624580029a5f12240034d2d890e001a695c485000d34a624180069a4f12040034d2588fe001a691c45f0005348622e80029a3f116c0014d1d800e11640024d1b800e115c0024d19800e11540024d17800e114c0024d15800e11440024d13800e113c0024d11800611340004d0f8006112c0004d0d800611240004d0b8006111c0004d09800611140004d078006110c0004d05801211040054d03801210fc0054d01801210f40054cff801210ec0054cfd801210e40054cfb886a002267cc433001133de20a800899eb104c0044cf3879a0022678c3cb001133be1e4800899db0bf40044ceb85f60022674c1df0009339e0ee800499cb076c0024ce383b20012670c1d70009337e0ea800499bb074c0024cdb83a2001266cc1a30001335e0d0800099ab067c0004cd383360022668c1990011333e0cb8008999b045c0024ccb822a0012664c1130009331e0888004998b043c0024cc3821a0012660c087000932fe0428004997b020c0024cbb8102001265cc07f000932de03e8004996b01ec0024cb380b60002658c057000932be02a8004995b014c0024cab80a20012654c04f0009329e0268004994b012c0024ca3804e0002650c0250001327e0028023000d32760028021000d326e002801f000d3266002801d000d325e002801b000d32560028019000d324e00080170005324600080150005323e00080130005323600080110005322e000800f00053226000800d0005) (q (ReplayFast.packedGroup 6 0xd6440b4faf9b1201627d6cd8509b536466c8819c9f57085c4094fa9842a204a7d3c21110253e9631c88129f4718ec4094fa18c7e204a7cfc7c710313e762b7880c9f370f8440c4f9982e620427cbc175102138ee71d88109f2b360c24a4f938b5620426cdcd9b086d397640785951cb93d0e6c2856502b2136c277880e9b6322dc31f4def9bde36c44da89ad135603bc4054db19b62202c4c3898b1e8625c404989729f2307d40fc8d789f1f28ac2a28a2c9f1b3604309847908c13e2e405809101da02ca6e5c53d1b953e267108eff0a8235fa7c3c6c10d8e209279fcf3f123539a67348c4e9f0b39a46264db19b622682798cf31128d3cbe79789569f07204c01b8cb104213e0640a85d90dea1a5a7bec80d093a3df27bfc63d10253df640685970ae53dee1da83a910453de640a82cd05a2204c2ec869e9eef2d2411f8b4a9eeb29fc2cd8a809ee72e6c35e8b9c99c3204c1078ce104213dc62a9814d1afe363c6be4f6f957a3d3455d4f6d951a2a3c53f8a8114e6218c5354f6b9692198c5a54f698d8620927b3c585101d3d9670a83cf05313d8e10988129ec3202c0588847015d3d7e3da83b1102d3d760e6835a9eb7204c7acc2171072084a791ce351e4635fa7abc6b90d6a20927aac49f101602e441c80b49ea706cc1fa833c9ea318747a7c4650c753d362dd819510213d2e408817d1d5d3d26408817d02de3d1e0af815d1af13d161c7814f027136ee27a85309b6b00b409b4dab86120e4c19e4db986ae205a6dbcd8108c136f628c85151af5379e40986110f36190a6f4c80d0aee22742b94dad901e13b42ca85889b531a143408d7a9b7f037442180e29b430aa415288229e833d046d08dbf1b5237c44ed8dad1bd2379c6de8db71b7236ac4dd89ab137a25c44c38db512e226ac4a180a3101536d64a5895f1b6a25c44d580bd12a536d64b6895b12d626044c88db51345379e6f3897b130e263a6f4c9871bd226444d28dbd137936866d78a049e83285c50a8f411b42281a7a0cdf113ae37e47008db39b5e280a6f8cdf11b6636c44d28f411bd2264a6d9c9b91b62267c4cb89b7135a213c4d54db19e82261c4c74f439bca25da7a0cde51bce25f26f2cde51e823d0c6d88db31e7e36ea7a1cf3112913d0679789589e7f245c23e89189e7b2b246c88aca9e772c0c6c78b049e732c443178b129e6f2f4417b8bce9e6b30b476b8c2e9cd339a462583f7189139a673488189bc3319c6cc8c689e6731bc6cd8c709bd3379c4c08de91e5e36e44ae4de79bce3ccc7988de09e673cbc4ad4f31928620344a28e47101536be4fc8daf102214744fd4dc795ee371c40b81cf15e93cbe4a9807912a93cb65a18b5716b22d245a58b3d10ee2cd2795cd7f1e53362c6be4f27838607d40d24f2589d614da791c5d30c853c861fb87bd07d13c7e2cb85951c693c7633688249e37193432b84731e2635fc33388249e33126424d880b102a0fd416581ad04f13c4e3328f129e2f15d44064f1598260db460a4f138cd635fa788c7c10f213c3e3ce87909e1b1c142fb4f0b8c221e6c3c84e419c8235ea784c80d0f9215c2783c80d1a5e35fc6a88d550ae13c1629a8eff1a5e35fa781c69510293c062b6880c9dff14c46a685349dfb091c1218d7c9df716f427785309df32e6c5ce8e9f0d9220526e6c25d1b993bde1f2881899bb0a6466e829e9deb07341aa4ef38e221c4c6bd4d4b9a9635442994ce79026085c6568343067a339c6668d7c9de318843138d7a9ddf0d841b18d7c9ddb025404b8d789dd70c7418d8d789dd3205434d88ad0d393b9e70682109dcb1a5c40a4ee387ea0c241f54ee198261d7c60a4edf9c4a0a6c76ec6c50d9635fa76dc8990dc53b6636286c30d9635fc2a688249daf0e843d188129dab0d8c08183409da720440c881191c753b46294813b10aa04d273ac2511ce93b3e37c86ff10493b360718d7f1b1e3872765ccc51af93b26015880a9d8f18546bd4ec598a210446294e699892312c73487cb10293b0e27a88169d8314e444885369d7f1d843b388249d7b1c6438b8d7a9c8713bc7214ebb9462291a75cc5cd0d393ade2e98d7e9d6b1a7c40a4eb38bde1ecc7294eb1860639fa757c16f10213ab61b888229d571d3445887509d53396431e4ea79876365461e4ea590be05ba751c30907d13a8630786e29d3f2e6c1568b9c9d3b304c60a876d0ede35fa74dcd7f1d33174c34f4e978b7a170406e4e9584a20f92749c5110f213a465b68b829d1f2f6c6c98bdc9d0b31547424e8d86220f7a745c87907cd3a262c7880e9d0f0c241f04e659cca317a742ce6518b939ce73988149d071d643ab88249d03186431d4e7f87ea0fa273ec74f102d39ee4098d691ada18e273cc80f02c2203473bc5950b1d398e731880e9ceb0fd41f14e618fbe3982739c27d10d209fa738c53f0a7139be46287909cdb14fc2a188249cd7304c1b28c149cd331241fd8c4a9ccf195c44986549ccb31646cb8c5a9cc71f6c730c4f50b09397e40881591c9d3976407858f1152161a72dc531114a14ca72cc65d0cbe209272bc5f1102d351e6a38d7e9cab35bc6bf4e538c9e22d43264e5182e22042713ce271029393e0b688109c9b365c20b4e4b82ee2042724c1e903c635e2723c065093e2052722c33d068633341b08d7c9c4707c47114e43875e0ec42984e4189e2) (ReplayFast.packedGroup 6 0x173481250af8e1e42ba858c75b0eba35fa857c5d1204942b60d48fdaa157071c7ed4eb19d622062854c1ad1fb5429e18b83151af1429605082ef058d428e40981b3073e3eea850c3f507d5427e16e86f5102942760fd81fd1af1426e2f48feea133426437682d9102942663788812a12f06d42ed8812a12b2ea45d58e9f171e2dc45bd5093902a1ba4772509190163f0c4208fbea11f018c7f1508d97ea301a798cbeb178e3cc2845cba1176542265bb8b90a10f2ddc5c55085969e2d92841cf39167142065928b389e772c9459f4f3d9e7a3cea83fca85153540ae5428aa0a0673cfc5374e0394b229ba6ffca5914e937ae6f58a469c0b282c5114daf9b5e287281bca0b143940f681d903d176940ee81c903b174540e681a9039171940d681a903716f140d67b7903516cd3dbe6e38f6f16a1371e79c8dc716753ce679c8e051bfe380c5764f399e722c9a702d0311c0a40cc5595031a05e40c454e502fa05a40bc543502d9e7e40b45384f3f9e7e40ac52d4f3f9bd63cfc5244deb9be637ac5194df39b5e37cc50f4da39b06323c7078da29b5f37ec6d78a0ca0fb322c6448d81008a3924014507b9b060254030815700b93cae12386690cde090c7954f718a96051c7b850798e0a11b283bc7fd0be941d63fe84aea0e70be41255071878a0f0a837c42f078139a621683789bc310b41724f35885a054a797c42d00d137e66fc899b1e5e3cd44d94dfb9bf237ec6f0899c9d4f3a9c734503fa07e39a2836cc11184141ae6078c20a0d3304460f5067981e307a832cbf11801418e5f88bfea0c32efc6d3505f97322eba82ecb97175d416e5cc8baca0b32e5c5d6505796da2e1282acb6f1705414e5a28b5aa0a32d1c5ad504f968e2d72826cded166137165538dc4a0972aa46e2504994fa2a42823ca7b1521411653e8a929be3293c5324def94a2299a7a0cf41147d37967a08a3c9bf337e46f289789bf325d44c64e0b98c2382a700cc6118c9410e8218a269b67410c5124f41a0863d045144dfd9bfa283a821d0431b6638046fc8def1be22762821cdfd142541066fe8a109c17318c7054e6598ae3992734cc471cd13e166228f849d4f30ac753503f98523a9a6eecc271bb93cde6128ddc9b4f2f346d34ddf9796377a747cbc91d1e3cdc5ea4e8f9d1e2f8281ecb9f20772e2481ccb75206f2d8c81acb4d1edf2cdc6e3cf39164537b65798dec9beb2bc46fa4df795de37da79dcaeb1bfd3ce67018f391e762ba46e38af89e773cec5834f399e722c526e2cab91b89382655b8e089c0f2ad47034f3d95623812701d0331c063cf45578f6f157d3cf679e8acca0672a64818ca83205f29b4816ca572057291479fca2f1bd7286c6f9cdaf141137ee4d88f2e9b5f3cd46d78dfb1be627444d78dea9b5f36bc4fe4f35933237864ba89889bc724246f14f33920e378a705ce0b1e6637846364f339e6631d2705ce0b1e6a37846354f359e6631ca753cea718723cd46194ea79d4e31026eecddd186e3cd46184ddd9d4e30fa6d3cda71e6e2f626d3ce8f17c9377e6ef8f3717ad377e7478be29e633cc479b8bd29e633a3c5ef4ded9bda3cc46e38b009e633cec5874ded9e722c726facdf51bda371c57f4ded9e762c326facf39163537de6fb8df51b8e2bf26facf3b161537de79c8b189bff37fc6fb8dc715f537de79d8b089bff3ce458b4dc59b8a37fc7b78ac69bff3cf456a4e099c1237fc7b78ac49bff3cf45694e079c0e37fc7b78ac29bff3cf45684e059c0a37fc7b78ac09bff3cf45674dfd9bfa37fc6f789d51bed37f66d78a009e5f3cbc6fe8df51bda274a797cdaf13fd378e6f18f2f1e62377c6d38ddd1e7d3c7601d880a9e272f145e18f1317860b645e24f138dda205278dc5930b2e16642ca8f1b0bca35fc23986511e263c72814c813101600e405980b1041a20fc77e4ecd895601e42528ecc9db31b2476c4e179032101c70b50279032102c70b4f6997362e7477c8f68a04b361c30f85eb0b89408e40881211e953de61658f78a0430b5c40a82e10cf21a6a792c53d1e493d7640b84071eb93c9e6c38f26a03f3614183810101f93c661348f18a03b360c045807100b93a8e40c83f51d4539d640c825107ea39d443083e8a03739d440c50199b0601d402e50179b0e06ac18281a4a02b010c02387b10a6139e60ac8e78a0271e5c3d387909b3b071c40b81c91b3939ee40c82671c3136c66b488131ada36c473d4cc1853e21bc1504cb5997e32d414e4cb7996e330414e50118546210c14e500f90223abc42b8172a01b20342bb88950ae9402e40c83e910c20f8a804cd8b0111401e1f38818a00b0f7c40c500387d22062800c355102d3ffe2c6880e9ffb16244074ffb8ae620327fcc57110193fde2bb880c9feb162c4074ff38b0e203a7f8c27910293fbe6c385c49b2b36543dd4fed8e96205a7f5c753102d3fa63a688169b2f365c3f44fe78e92205a7f2c751102d36666cc84309fc702d44054fe19b1613027efc69d10293f7634c88149fb7361c0d24fd980f220242564fd78d3620527eacd930e153f4e32188129fa319044094fcf9b0a03f27e6c27b10293f2e14088149f93364c17f4fc79b1a142a7e2cd8300b93f0e05c880a9f8302c44054fbf8166202a7dec0b710153eee10788129f7336040144fb7841a204a7dacd8f03c13ece1ad88169f63))) (q (q (ReplayFast.packedGroup 6 0x6dc40a5233901603a40198fc2a463071c14c522f826e32ac09e522d824e04a46bc522b9eda294c52e52298f261e6441252278b4616846bf5225902e35fc85885e51cf9488e17a80df01ba01cc0228d78a44348147e488229fc705f409081369caf073c72b4fbd9f7a20dc7f151558bd6455290fcfdd11563f5a90ec09101bd486e9098ce31af948665a48f2b1695485e409802f2181485623d87b30c99484e15782b5104548463d788169c8f391c406520f83d607bc6bc520d9022046c7a5520b901e1f6c27a8ffea31320545b98e9f23114826408818d011e3e62903d099059a1b8a902c2390476208a901cf77167a2c7c59452019fe6229c7b351ff8ac220328fec6110f213d063af8369102d37968fc8de51e8245fc50c4f419b663d028fdcbe721862fa28fcc9cd020a273a84fc7b118694506799880aa27f44fc8a088149e27202c789909f102543968728814a3ef130c8fac4a71f2947ce408808f0322451a8f8c08f023e47028f7c81308ca3d446b28f7ea3db04848f5c3ad071547a638091aea3cf0b2c85250c5898a11dc86251e59016025c0be802d1f81478e7c78a06a3c3205c0e683ad2001477e274854b0a71477608f91b8a3b7205424e86cb1e054766137826d1f81475e01f8ec91f71475640c84071d613b4e408808f1da5474e33090f8996f194c77f8e34996b32d465b8fc2a3a335ec6de84c508ee36da8e7c5c70bc23fba8e6c9ad01de26aa6b1cd631fc9472e6bd84e11b7a20346bd8ef31e85472616582c6a38f34c46908d7aa38b073417682a2a387130c2628d7aa277205489d8812a227203c89e84f5222636f271fcd7b1d7a13cc71f515190261ba48a850efa1de203a8e0c045237146fe3ee87e3200546f67ed91a5039646ee3d8864ca37300b47dc51b7a1320b2c37151b590321f747cf51b38fba103c15150f1901e128c87851b1902619cc3ca8fd2a35f1ec423d8dbd218d42de4068595216d46b6406859509ca3c5a8d5c5ef0ea946a63d8847b0c99469e7bf8d651f4546960e28fdaa23b01b488e4d639ac63f9a8d1c4d709aa20928d0c81102fa0484728519f8a7a13a46e75139902638d489c519d96d2443e5c08b93221d466e4098e351afe17547e95137a26e3f4a8cccf5f0ca14076030901ca32f14f46bf51959dde0d028c9cc0d20da442460d8c1d1cd6300c60451918b923fba8c7ca7f0b3a2a028c6c80d0b2e12748c2518b901a16bc2c9900ca3132dec8c3cb8f174946164068ff911363fea6fcc9871bf13ec61968fb09bc713647df4f339e6600ec6f1518396522cf28c0ca2b0aaa28b2739c81500c60aac739517f94560514516517d97360ae45ce517b88ea35fa8bcd11722ef198487d517589d63f946ab8538a2e736948b8c8171b7221b47d8516f97ee30228b6ce011c15349e6dd84f51a4d45ae5158553145945a652a8a5c9aab203c27485391aaa3a2272ece5d101d459e2f882a2a2cb203c2748fff1aaa14e28b1c02d21a54586177915f81c2337470e515da2b23a228adca7f0b3e2a0276ecb9b1dba2e728accd411a763f5a6a1cd491a863f5a8abceb51a8a3b9272ec4e91cb945562e68feea2a706240c99106a2a3425c873514f83ee07cc6bc514d82aa055c6bc514b831239428a4c651115e194a8a3c81102fa046472851459456152c5165143902e301473590671816306c884514195ca06dc573509f9786427c5e2513f95ca425c573510786be441a7cfc8c51f3d44f627a87af1b76349e6938538a21f417c84a90611776418c6ef910ea247164c891513b8ba63f4c6b58eb4a27335fc79185d3226f223c7e851358ba6358475a50d9901e165486c4de7902617646f35133893235ea898c4070fc2205a6bbcd5b1aee2092897ce471f8144b64d689ab01ee03ec6be512b9de63c2a894cd7f1c4a178c359512789323f72892cd811e8d448e2cc8824a2432e4c5d4511f9a5e34a429d511d80be3f1288dcd171a2634a47824e5f831a397a88cccef1045445e71a8d7f222b178c32b511389523d9a888c7af1b75443e8338bef221244365fd8c0b1835442e2f787ad0cad442681f8f371cca3e147008e851c153b4e7698810a20f0d744114ed382fa3b4a882c159101e353c44b8e78a207165c6bf510183ee07cc7a350ff8a1a143c6bd50fd94ba29ca87dd0f5115e43e287bc81308ce43da87cc4750f62194a87bc7a11f433dfc4558fa0a1eb11d43d88650a1e712647ca50f18b2e3fd2877c597094a3fd2876c8111c9e21547cc50eb88c636da6a7c80f09d216547ff4d599ab2353c7ff50e990261e6c2ec90e79f4634b47e94e9b902a389c712849d1d3543967128d7f0ba63f7a73cc1591cf2203a871c3a70715438628d8f4aa1bf12647fc4e7989d239e286ec7d307f62052849c815093a424a85ad0b5101d3e0640a87d11f01436e409839700723eea86cc4ed1ffd435e0e786af05314356405803301f63efa869c13910a204fa868c81503620a9c7e550cf8f6636ea866c5cb0bba3fba865c2ef01220b1a864c7ab0a8614d2755ceab102d431e32686511abe3c12862c4651b6d430e38e881906321c6c40b50c19f4e219c7d450bf902a12643e89093902a17648494e77901e13b473b50bd9afe38d42f28656a1771b9c3778e82a1733c7c71a90b789ca3fe2791cf23102542d6251859721673a244518ff4a04b) (ReplayFast.packedGroup 6 0x4c2e5038e05146a28dc8bf8a19206d3a964088ea51ca1397e72f8810a61317346d48feea60f36f4298530588f64bf2981cba5174e3dcc5c39086a603205c27a87af1fcd4bfe12a868310294bf62de8dbaa08b2d4c7bb92489f2f2044757884b1f2d4126824904514fe2a0453b8a6b10c629a2775c4211dd640126fbcf9d07ea402a91ac159241132ae1a0813d026e32ac7774da79b4e48d2831cda720c5381e7038df69b6736cc51c5065a08628ea91ad23520c937b691a8bfca07b3a3c5d08bb89e633cc489f914123f240f26facdf5227e37b459952fb9bea2cba91bcdf516593a3e74792369bbf2ef46ef52f99d3e205476e85510a9a3da2951c18510154b3e77992cea59b32449664d0f9a1e4a8a8f3c24d23cd45d68ba8816a20b47fc88252c19a1e4b026eacdd5102d431628790c4a5ef033c65080c52121470604691c0a2ab18348aa5135a26a2052870c51721c1435e20790d6a04b1a048124e7f8e2a206438d8e7e9ea33d444094da39912368a684cd111a113d667ac8812a5030c5494052f58cd23bf43379192a4e31194938525586ea4952979c30b049e06b4793527ba4f6204290fd21f1029477604b91dca5e3157424b84a11f293e867d08812a183430440950af8d0242ba6ebce471bad38168208e04a5df3d342dc8e3aa11f423c40552838aba4a0a976cf4d031a4806900880ea5d718b43158d7aa5d3038442580daa397472c40652e782be46d440652e599e2208a971c81908423e6a970ceeb1fb54b7e2ec87d10d414b761888816a5b7176440952d98dc63b6c728809b10154b5e5dd8ddea5ab11ec29852d3a1861c547cd52d187463662967cd7b1b7a13bc2ad92c4a59b429c8d252cb87320d741a150b9901a379c3e890b8a36b46d440c52c99e9a06443d88dbd258f11e486351b58cfa1f242af91b4a58b13847d652c39ac635fa960cd0b0cf617b495151afa35e46a27cfcf9f103146be2f491aea57f150429b52bd8bce44f46bf52b78fbe4adc40b52bb9e9a394295ccd091af53e76186830f1af14a3e406928f1f394ade3f187dd20160c0c40c528389324a0a95ac2f1058d34266868d090ab638fa959c09d013e35e2958c093101541868309062a55f3b8440b4df39be648e475d917f14314ab606f883d01c54aae5d292a9a46e2edc74751978a82465a896cc9d193644b440552a78bde0a6a952ce6b1d3a205a951cef30ba23fba950cf6b10254a7e5a488771695422e8458f30a53b1a1c12888149d8f186c763529b90323e6c43d9006a5331c0423d8650a22b1bec88a5297884a1fec40852958bde38c27facff5113e3ff286ed0dd10194a4e0c680de9bab1eb46ea52918236047c6bc4fbd9f7a202a947c8a71e014a3688380f501f23bba672cce51af94a2e4078a691eea29cc5444dfb9016261c6fd510da46a4432944c53d09d214e2943c80d0b2a4612730ce61101d4a16344868b1af54a0e34584a91f294a0612c81a903c6469293fc80b011e0324848527d825232240f8802f22b5447e0178fba9edb2a3c7b68a6914e5469e7bf91a7223e35fa771c25108163b8a93dcf971092393a93cd0b11fc949de0e1824f215149d604f8fb8a4e70c4c855515b9af23bb47dc518fa31e456c6bf52718a1e3e32937c09d24d13ab66098c151e2a3ab2913ca7f244e2a02936c17d0271393615b8e4c9dcf204c1c98ee6a4d705240a58822a4d301cc7e25267811602346bc525586ca0dcc40b8d7d0eda49527c1c2d3104533866708f831af949965d48c1b1776302c6ef9263a46a2fea930c1cd2021497e1b3875f102d497606c884701b5496e72b90109d970a7c435829ca45f04f49178eca9f9b20547e588411f99459e2f691669c8f391c4055257872e495a92ccd89056635f292bc039026d3b9e40981e71dcd3ae640a86e91d7149566c48d7e9eb3338c6728f58a4a7204c0d98ce6a4a317b47f7524f90260b5c86d524d8292052c6d0524b9e9a3ffa924cb3516a62d547b58b21210135ae7e990e71ad5491e40985d90f363f4c8748d6b9ad635fa8ffd1ff02b6203a922c0e700de037a65dcfc119763efa921c811084e02648d050e3871a438a70cc81902b23862920c24d01320bb48e4523f945628b40a3814d1af9467609b8ccb027136e66d284f51b7147ee07580ed10453a1e40c83f51d0d37ae0188daf823e04da6fdd1cd1bf5464e6c68d7ea13f427c8c94f33a3f228644058f33130e36bc75d91e31bd53c4e84f8f1323f62d645b58b532339443e84f8f1323f6443a8a1d09f2285442684f9108a0c33c4c8304f31a3f63c4c7984e8f9e263a3a820d1f920813cf689f8f3c9e7347e489f91411e722cfa6fbd13f1bed40be8fc9141205e2a826fad13f1be9413689f904c9b6747e46d94dfda3f237f2821d1f9208540d68a0913f23f240d45c54dc7a3f244fc8a08dc6a10745048fc913f210540ce8fc9141206540b68fc9141205940e68a0913f23f240e27b7d14123f244fc7b78b64a47b45048fc8daea06347e48a09030a47745048fc902f153548e68fc91411bd537ce8fc91411be537ee8fc91411bf537e68fc91411bf13cfe8fc91411e7e29d26f8cde51be137be6f28deea07f427c81f4ea7a13e3a9a6eed09f1bb93cde84f8f36a0cb47ec8325063a3f6418a6efcf131bbd369e7898bc11b4d48de8fd8beca46b47ec5f75097a12e)) (q (ReplayFast.packedGroup 6 0x35bc6b08e7ca5774aec88253fd88fa4ba29f8c55b1af533ae86e8e1b068e0d0a7b1cfbb1ec633ac40693f125c94fee3b68d7ea7f319a46bf53f7a7d63c9c7a353f58cf21bec37153f38f1e4dc29f8d10706860d143e88ee9020a39342cd8ff8a29720440bd914aa7df13747a153ed90320fb41fe9002a7d7204c0188fb9043e3d8a8b6ce9f16e1367672b88171cfa228c6ce4e858b2e165489186671afd3e166ee8ea71f0a3994742916ca7d334ac29953e79c2a3c9a846c8171806302484653e5971e4b5c5d292632552302c5fb8c1b18123a9c60b8e651bba45b49f1cf851d094b967dd8f6319d64b926f9c3b32409401e40c83ed0802401a82ac3ed07e2208a762d0dd0fa20cf26fdc5ed26014c469888dfaa64b4c9476290549dc33b1477051439d8a37b48a153b9a7724c446f94e8fa64a4ee49888e8e9e634c9498893b91e61427e762909e9e274c947628f129e674c449dc8f32a21f3b148874f399d8a450a884cec5221142169929084a0874ee498890431e7140be98893b9205d415e99290569d234c947485035a64a4c449dc90432069420e98893b9210540ce98893b9206540b698893b9205940e699293b92622410c81c4f6fa6224c949dc8f6ea47b4c4491e5031a6224ee4818523ba6224ee491d5239a6224ee491c4df9a62237e275dd3b91d753cfe9dc93111e7d37c69dc8df09bcb4ee46f28a4f14cd39967628e649d0b3b1474253e1a64a2da29efd3b914994f769dc8a4aa7b74c945b553cf9d7a13cc7f34de99bd24f3a9ecc81907da0ffc80153d786860d1c80153d5807a3ee29e9c477260d440e2ca9102a0fb00c483e4fcf82023f3a9e8c7df26014f3e7fd900d21ba4d229e6c703235133de0838fcea2330d0488c833d19ee0d0267ac81907da400c67a83429b8f4ee499293111b8e42149df8f6ea79711ec3d88534a05740ac70353c980724f1e08093c5873e04da6cdc2f31b354f0e2ec9394a783204c1cf8fb6a77f4a7c59a4ec59d8a4efc40b8c510fc2314a762cec5101d4efe628840f18a537be9dc8a4d1bdd3db653c8f6ca77b166c0b2880ea7774ed49cc880f2263101c8989300a77329048ff8a42a457203c5358a7724554ede40c83f504ae3e6a9dac81904be102c9ccc819273240129d5c5e527554ece9318c0aa0372064205901aa76338ac75a511f85ae447a749c7a11d2536ae0d98daaa75f14449c853ada0fe3cf2773c8131afa00d4773507b80ea094c83d50199af23bb470a9018a75711e432953a98bca194a9d3ca7f02c62a029d2c811031a028487653a3831a04840be808f084205e27f7cd7b250a3fba9d0cdfb262325c49588972a6af297c5399356a3ff47fc98888109d2b102c74a539f8e0219629ced23716814e6e30b861d1af54e664408ef6a72f205478188bd1fb94e5640a86e91d694e4e40892e3a3fe4b8a862c61b21894e4645d8790a71f1ebc3868790a71b4a8c2d28f96a71739f44598fe49b5f00b46d7519385661b148c95389807600e47e85369901603a49b44efd96923bf45a5538796ae3cb45a48b4b26b22ca43349227270b381c5448a9ea7072d2497ad2f516954e061ee83db1d5d4dfe6498f48a1af435c40b537da5522fda9bdd17d101a05f40478039026e46740828d7d1c3e36247fc85951db9411679d9044a6f32d241238b4aa6ef11f4111864ca077040419e514188fa0114329513f9fe232fc7e551f98a9614ca80fc109203d3a3e8218e8f23f244fc8a0903b1771381e8218e069e63410c7984f3da0863cf2704d0431c11412e821904a9b8b410c6e24dc7a086371a841d04321053dbe8218f6ea6eb0fd41818342a327464c6be5199875a46629b9c08f01de037a661c1bb1fb533166628cc302793b8660188171bda302c84f906d17ee44245f98ee11835400604c880a9993205c0e68f5d199240029b8c701218d4dbe019814d24d94db61f98d98a6d7203c2de84f509464802949c07725254da64058033212132e61518cb90531443671b8475217941565948b431e5a413c5b5905516fe41645c990611752419c96b910d22114d9e01c8fe29a1b3444686847b260d4d9638992c4a6c73dcc5c35169951a3db47ba9168a6c33944752924aa6bf45f476e8d891ddd3d064098e351e46119c7d04d459a8a1a4c3488d6aa4bf497c7a08d7ca57f11d495f535d89d6151c29c52c78c4a4b1a9adca2b0aae28b29accb490cde2d2a9abca8b14a6380a9aac62508f219329a9c8171fce22fc7f653518dd2183c76d534f98060d2c602508d982e30647708bf321194d366098c150ede4c8a9a5d1c31af6186c3715349820a0cf29a3cd171a3643929a2c6e9266d4d0e23a85410a694d067238ff8a67f426437490daa67b02ac0568fbaa67733341a1533988ee4bf299bc6fb1d414cd627185950a7a3f1a87dd11b21f53e0e16f8f82a66713cc7d65331a4f6202a997c7ef10314cb608f907ca657174c35f8fdea653203c3ea85991ff9410e55692a3155541968329043264e2882821d04314714c9e5158a2d10ba2862992cb6116be09543438814a647304c92a8c14a6431eb440b531f8b6e0284408531d994e329409f531b858e0b3c1648822a63306f47ed531790260e4c0d58fbaa1d7186c8754f938daa3e4a98ac80b05ae00e47b05313a4ce368a988c56310194c3e41285990f9a3fea986ca351f1e) (ReplayFast.packedGroup 6 0x3eec017941d1c2a09446c2815d1af6386c893533d8cd244529c6c811011e397c4078511233e333c712880d080e47fc2ae88a7271a3abc70d9005267a0a2c14893fd101a204c6c5849d251e3c048108105195a46529fed1af27fa431a839cd7f08ea14d29d5cc430f72345c3348edd169642148b692a91bda4eac3e884e70bae1cdc73a9072a7572fcc7358e7520d22dc49f28c05269e46449d583431c7e4374a1b50739ade3ad2673c80d1022023c4098d8b093a165c8c68de921ba1f44951834319ce38ec16982df22a54bde408808f23fe3d2aa03c7ef103145b65be8b8f260645b45d251558e2e45527fdcffb1ff24a8ca034d698bb21e6c6b4543989c64032a19c7f7286550de24c8d6699eb097c1668099058d39a603b925c9db71bec3118edaa1d711bc87553f7a1ba3b147cd81011c513516166879b0fa23e047bc8499273635129f3d0831b8e42147bb8b1ea86b225474d543390160dfc8f994329f0b0264958941ea8672044405943302fa1fbc7c2881706fa0dec1c1838506fe1ee4a1a90dd25360564407880d09ea1f447628343020633bc0478e3b1e9a33ec8a593e727ee0eec30c83bf1cd233d48dc878f202933d61a188172536056440784f5101a05748ff8f471c2a3f6c8018cf51cae06ec3f08cdb06ed50d61c1880b28664cfc408817d0fde3e1440b837b070a0dfc3dc943509ea50dc8ff8159101a023c8a58e3b1e9a4fdc30c94391b0246e4016847d25ee4054936853322ba1e2c28a9133282950e654b931128664c2c9ee9435208241949ef8a6310223e14a1b815914d229dc8b48aa31c1220345298a5d25162a7c70392fb1eea50e44cb880b239a3ccc701907f1e7a2cac79693db07060df49f38b35167a49249f08b810fde0dfc1c2808f229605f471d93f71ed618646f790491b8a37d45a1904f20ae3d340ae91ff102e13d499f8c43130e0dec3dc8f471c2a3f6c72b81bb20e620440be8385011e38ec67d8f4d06fe452c8e6880d1eea294c0ac8a691432281c6218a9718060df41bd8383281e0bbc8f382c7163e2dc471582c9059e42045bd8b87210a2e545c7905f212a4c0c6ef8da728023ab467990671456434c09e8e8f0066040c6f68d7d181645f4798908ca0e741cc2cb915d26c21f847515073a3a641cc6ce8b711cea0fd43f083431ffe3d647f64d9d8f7241cc5f988171d3a2ec45958f2d27b62cd459e924927c22e04405808f23fe13d40be8c0306fe2dec5ca905f20c2419c3c4907317e6205c74e880d180637546ce8b8727ca2e6c5ce917d1dba464c2ca8d53268248ca66dd1d31ffe3d663b69102a0e7205c38690b11b3945762cb915ca7cf05748f893e6a7ef33ec047815d02be05f440b837d06f60e0c1c2837f0f72204c7ad90db27ee00e467882d305be0eec936919d25ca188c1e383bf19620ffc8398f3502a24f642a582631c2a3cac8ad8249228203540688f5919b64a9aa1cd435102e1ee43c79304a7ef05749fb93eb1c2950de405881102fa0e141bf8f96a86b202c4088f85101e05649d14d6989ca1cda6fdd081210949462e692509c57205c40791ff101a20443dc87df220a39842548e2b0f1637ec6de4e2b9a4e1ba474d540f84be0b348524eb99ac2357475a4ccd902e179c37b8ebf1fd950be23b8ebd093247daa19c81110160dfca19808f234150ce40881912866437467d8f4d0fda1faca17878f0fde20447c2881710160df41bd838306fe1ee46e5929b02be05740ac8167101e20348888d2709ea1f443e68ec5112a11f429c83430a7e150c7368cef199a4cfc6c981891d721e341be8383070a0dfc9ec836f04c638548ad927d1e3a3b24794940e9d73208c6cc82df05b6204c995919722063e1c7ff8e891d721f8479084a11c2a360471f543390220644a19540184be4f6498d82bb05ce500441154339e9a1fb43f5942f0f121e3c3f78811102e0df43dc8dcb2866203c69384f50a7214fc2a1918d1afe358c3f087d51cea39b47158d68a86706344084d698d7e3ad46b48d5d1cf950c640b87df257a4c02a17c37f23fe202c1c28811011e3d2aa16c55b0aba35ea899d1cf2266359aa15c6bb243d50a640982cd1f75509e2eb87369f0b1fbc40c53bd94fe4ef45404ccf8a224afc44f911a9c9f393c6678eaea847205c2f39422a11b300c5fc908d18123e128c8c5e12321432e12f82cd219550962778fac9f13372c6bf84711f113e1660e8f84a8471db47f64f038bb23c0a947d28f101950868fd8dbea51f1f44273928ea7cf4f9c7a34eab91463aaa8f1ca1923c5507e31187010dc5446e88d90f49bab375440b53658a2a13bc9b2541d9032101c855941b9e8e40129e8c5ef27a1478e91e91e2a1371744388909aa83345f46be941797360acc5ce51e39d76478c9dc4eab9a2e346c75553e5966a2cac7968b3d27b649245bf93e4a4b32e6c5ce917d24b23b7265fccbf053550562a585531afd3aae40b90b11fd63aac2f284ed1afd4f965c993e117522dec9f24dd58fbe3752a09cd8b1afd350e6b38d431afd3e7e2af87db1f3d5046764803d24e94f5676493d4a81f1e3c3be91a6a81b42d46bf540ba1064212a04d1031d11484e0808fe2994300f465080d1233a330466e92131af94f3e40b93cf1af5501e082813c9df711ec77d5405a7a2205a872c5970b2a4392a01c4a71ced50061f88d98a7ff)))) (q (q (q (ReplayFast.packedGroup 6 0xe40be94291f7e4f040f781eb19e233b47a3939921da33e41ff8cd320aa4b4441153bb902e13d440880a11032108c12f9399276a43b49dd87e11e9a4bb42f285eb1b7644f499f910308f212849f88ffea8c74964a31545ba8b6310c40c8b21140e37f48328def27be294c5309049152e37148268811101a3dd44098817170e1ee46118bb1073e188c405817d1eb22cd494b8ed3239a48d450c930514d213d44cb8a771bf22a34985903715464f747048a5d246e4a2c5398b41153e413c9c38e0727b62ca482b8b3d221e2fcc386938f130e3ccc39494671c0639f49f0907f0bca2e0479e8b932102417c84a92d71b4e3b84954916d210a371c5a48cad1695443e59e8b211026300c40b910f182630541ba876d0ede0dcc90c92591aba2d4c82c8ebb27c241847018b8120fe2e4c79e9095210238fe96b8e3ea21f204c8878f1327c22d245a5904528e319a4121946f9e7a3574a36d1e720fd519e5a98b491026281c8228b531e7a2d2c83f86690486519a74ac1591d2951ae8918ff8a8d3057c0ae8f471f3a517aa33cd5d205951961a0888106754fae6978532a8b72064408945b10260e7c9f5815d02be483ca14880aa8c740d481e53eb90260e7c5908a97101a3dd45038dfd20ca4f7c5298a6110322044a2d815914d229dc5468aa31c1248dc430851b188637bc8248dc5209a205c5c38c2317624fac59a8b41209e518c4cb8df926164f7452e928b14e62a7c9c38e0727b62ca482b880b130e00e40be8ed3239a478c8ce8a191c0641fc79e904521024f845c08b9320be425496b8da71dc24aa48b690851b8e451490c53f996922d2c9ac93f8a8c7188ca1d8701242b36f42f59214a7d7204c1cf815d02be39249f58263061a436a9f5c15d1e8e4acc9f5546182ba057c4098e49288a3d1ca2fce1521b541165909045102551766c38f48a8b7206494b851b1022202c0be8f96a233040c88c54598ede4952a2bc17d278949264088eed1e954a7e9f0929f2491515640880991e9534362778d0c9e630bbc79854539b1a0542839cb351ed641ca9e2c03927894c7627485329d933b2498e8fb8a8a3050c50c544f83ee47c2a26cdb90a6137ae1cf8deaa8870bbc6724dcd823e046c6e694432521512e5518e08a4bf304c92f8c14a8930ae48c94ce5880e0d34a1f90a6a853204c01c9428a463101c6bc8e15246132c66588ce4a88f28d49ee4ed1828e3b42a22c09727d5510e90790aaa8833924966543f84ca3cc2a1ecf71145950ee24c91f6a59b38549668d78a54f2d4c9f05341807249b27acc22104523d6a9f5c81303d24faa6cec03b00723e8a8fbc55d23ed42362ae8dc89f6b08dc7da4f3180e60a6297ad24f18294de69bc94189f8f13b43ae84e50b2a3f1a992cb41209e3a445908b8716524c9459e8b9b173a3c4c3658b491682413c7488b2110262e1c5949325167a45f497a8f12a4cb2e1c90c925916ae41649ed906116fe419c5c99264a8033aec52f4e2b8e661cbc77251e79d76380aa1bcb9b173a45f48c94e3f9dc242148b692a8a70742049c19084995b090c6ae502196562cf28c9c6cb232539066de8e409e03380c9d6528f96a64f845bd53fd88e214ca893cd27267d35765158a2d247e4e366c594149ac32e1c53b91691546382491b8a73151241445a08a9f16ae381c9ed8b2920ae41ce59e8f12a4cb499488453ab97ee339e5c792aaa5ef2a7c7034e5f9d76297c5394f6383860a628ccced727213ea67d48812a1b7070c7ed4fa99f5620ec7d45303940e2e94981917d282e421491f9081206340c479e533fa2ea4b0a927c37306ea35f2795c70d1e15501e3fb9406999f19bc87a540790160dec1c18f5b102650cc1d7838506fe1ee44088623280e333c01c817d24da46740478f97246a46840ae815f101e3d3479583831016333c927943306fe501c1c2881306f6204499f803902fa48d4406880f1f2e436c16f83ab011e452c8d092e507fa057c0ae91ff074a0df417b86fb2332098c1e9915b018a3d547b15199902205f47cb815f02ba023c8a590ab1e9232848ad4f2b8f1e477c795919908fa456c986c26324e5333e1bf8385280e202c408808f28660ebc1d6837b07060df43f7877d0f12333c3c4877d0fde2c84988904120ca37bc9ef9433075e2864510930d27ba298c8248a971b8a41341bf880b280e0e145298a5d1eda2034408808f1cbe4a2c5528e09246e0eb459a8b41209e2a7c7038b291e5a4f6c82b8b3d101e3dd453483831026432c5d891cd0c460dec1be86cd0df61c045c389971e66380c83f8f3d24924f845c08b9320be425496b8da725ee3d348d052f79026432c5d88b3516422ca459e924927c23cb49ed8b811726425496b90811022023c72f880f101a101c2888f5b0f72467c97b8ce72756465c8394ccf999e3d348d04ccf8f72202c408808f1cbe203c3118ccf16424c4482090651bde4f7c50c8a21261a4f745319049152e37148268a5314ba3db4406928b154a382491b8b351682413c54f8e0716523cb49ed9057167a3dd4534881321962ec48e684070a223d6c8cf8edd1ac220440478e5f101e14448cf8623199e3d6c9c68ce7267a35fa6b0cb8720b23584408808f23fe3d2a6b0cce7218e4b1c6bf847b0cd2265c5a586571e662d4c2ee8d611aba380c9f0907f17023cf45c9908117524b5c6d393ab2132) (ReplayFast.packedGroup 6 0x29747b68aa31c12203440b8f9f0e2a2044861908d1032108c12f8e1925162a7c70392fb28b6202c6f790491b8a37d45c387b923e6205c38a881121862064211825f1c32203c7ba8a690c321c345f98c4301322a5c6018c23285e265c17791cd1e66380c83f8f3d16563cb45a193db209e415ca3f8f4d21da057c0ae947928f62cd458f8f6b167a42045a9908527c245b45be8b81171e2e4c5d5905f20c6377c9318c0b20da442460d8c13182a520c1ba837328a551fe40b87151022430c40c842304be386440784f50c321c345f98c431806308ca3f815f02ba51e4a3d8b35163e3dac59e908116a642149f0916d16fa2e045c78b931756417c8318ddf24c6302c83691091836304c60a87390e76336aa3fc811102e1c5440c842304be430c3748e19101e4b4c9db947f27e243747ff91030ba644d49dd8eb4a8a701e470e80dea77735bc7f6542f89ea1c5c2de943b285e4c1a7cfc80b211a20347cf91ff277610ac40853bba7761fbc9da53bb902202648ff945502fa403c28d87b9101e157c9dd4f9f90162044846809908563e7c0a191469f3f42347cf88110856514c40881590fde4ed2a29c7ef10313e7e7cf86e121193e7e54b8a071bfa41949ef8a5314c24c4498593dd14ba3db45518e09101a4a2c54f8e0725f6516c84688110856202c40b880f1f3e18647ba8a691bde41246e28df5130e05f404c8b870f72308ca29899705de47347998e0320fe3cf45958f2d16864f6c827905725863d342da85bf21da38ec922815f02ba146c08f929128f61e448868d87163e1b4476b879f0f2a2fcc79d8f6928f23e74a3b9059166a4f847b59081170242145c9916d212a377c8319035093a165c6f493491f1a11e431986d70ca140d65f992631806302c836881709ea40d462187db07aa51647f2503594323b84884903d183640d48a29322a587281c6fe90651bde4f7c5298a6120922a5c6e2931126164f7452e8f6d154638246fa880d25162a7c70392fb101e3dd4534880b28a647344cb8f331c0641fc79e8b2b1686413c79693db20ae4234a2d88110856205c7cf861909ea261c0be8b870f724b0c0af815d28f62c7c79d947727c22e045c9905f212a51e459a8f6b22aa4204842916d1bbe369c6d7880d09324bc47b58b35163e203440b91cd132e3dd450c8a971806294c5c38a0718461ba43f78c431dc242e45f99263181641b48848c1b1826305474e876f06ea45aca314daf9b7a4c1c3c8913d08f21b4476b8d7b1e86041426e8daf1f3a3eb476286d707ea457485e5459a8b20d0aa29d45b101a4234408842b1016205c4078f9f0c3205f404c87b90b7a42d496194531b02047c0168e5101923f0c72391f51959514e40885bd1e8e361ca1d945323d14b0e40b880f09ea4b0aa41c80f09ea304c60a87390e761db47fe9481a3a6440a9a4d2f11f0e35ec7a18fad07ea4d22961c80f102e51fc9f88fff0b2e4b0aa3fc81102fa0264a2a900f0a36349aa3ec5d30cb63f42a3dd20f281d51e6880944f28d14b0e40b90d9258551de7b58b52a8eb440c2bd85791ac551ce6bd8d23260d32b68aa847b1c81443e85a90d91afd3e7e40c87c91f3d4fc63f087db27514c3e987880ca753206412f9398a8a74404a34508d8fee20443f78819252e4234405817d246938fe7ba8a6aa11b1fbc40c9297101647cc405908d140e37f48328def27be294c5309049152e37145348a77101a203c7ba8a8d154638246fa87ef10324a5c621881128b618645d88817170e1ee46118a19221a2fcc7b59305132e023c8e68df926164f7452e928b153e381c97d9051130e3ccc701907f1e7a2cac7968b4327b6415c71f8b3519da47c48768d8304ca3d34a2993a91b754cfe3cd870d27214ea623c8ebc9c7f300c40b8a07167a2d4c78993e1182630545c0876d06e62e4c6ae8e3ea3e320440be822919da47c47cb8f9d28bd514e40887b9011e20646769452a8db51b479e4f299826305474e837506e63ca271fd08320be425471f4cf98452436a71fd0611c7d514e87693991e9a44c43258dbaa21b1e6c9c7508d8fde206494b880b23e6205ca2d91551022202c0be851b101e1fbc40c92970c3220343dc84f51b7a15740478f971c763d3484686d51a6a39e47448f1f0b2e33b4886508d940e37f48328def27be294c5309049152e37145348a77101a203c7ba8a8d154638246fa945b1ed6205c8aa8dbd26224c2c9ee8a5d25162a7c70392fb20a21fbc40c8811101605f428d849923ee023c71d8cfb1e9a4a5c7cb815d229647344cb84f514321e1c62186190dd22ec45c387b918461b8c84692f105ee01e44c38f331c0641fc79e8b2b1e5a4f6c82b945305ee08b4114864923e244c467c5453966a0ee459e83bf16a63cd49f08b811726417c84a92d71b4e3b84954916d210a420c5158a2d228a514c29693a899a7367486953a99c6a4ea267cce150531514e67994150a6611f423a92e91afe03a4a294ced845247c4a345225902249ec71d80971e8d4f1e951900ca8b71fbc3fb881928b6203c40881590816204c405803902fa4a5c9cc826504c64a449e3545f8236047ca2f92909a2f347468b8d1b24494f1e9e39248a8b71fdca2d53498ad215ac7eb52c59bda302a67ac2ed03ca33d2a2dc7ef28b53eb62798fad258a4d22a2dc81110262064a2d825f08460e7c4058099059a)) (q (ReplayFast.packedGroup 6 0x425496b8da722864aa48b68f6f210a51de5158a2d228a051c90c54418652402aa28d037143251448a352df902642342038811039a4b7c08d811f208a51028fbd2970fde385a822c2f5287d4b7e409880b102205f484681cd080e0bd483e943f27925102a17c62d0c564b3a8a7d455241a453aa41c811290605640c6929721da023c4055483a11a0d4c1a5834f080e294c4068b870f72520c12f942f05de3cc48088299197201e4405915525be51141fa90dd17e62a5c407825f1022108c8228ed3014218648aa91f7132e37e498593dd14ba4a2c54f8e07166a28648e6817d1eea29a44c38f331c0641fc79e8b2b167a51dc9f0937919a652049488fdb057e44bc096813106814de659a8a071bfa41946f793df14c2412454b8dc514d229dc4078f75151a2a8c7048df51ed6414c6fc930b27ba29749458a9f1c0e4bec5a08b5727b6415c5b88b7f1726417c84a90630dd2204405084230c32308c7eb8d67056648fc841908522da377c93194811b9a2c7c7478bf7213e1fbc6214cd38ba61b149ca5481901e13d44088f971c7647fc7a692ed1d121d1ca40504589ea2044050842328f24fc497690eca29f453ca2f51f7a60a36f424c91f6a85f2044a41842304be42341a9834f080e204c405809921963cc40f581ef1b9a3d22a41ca071bfa41946f793df14a629848248a971b8a29a453b880d101e3dd45468aa31c1237d48468353069e101c4088b870f72308c5d89483132e37e498593dd14ba4a2c54f8e0725f64a5ca178b351682413c82291551ed62d5c9ed9057101647347698a1925be2fcc3f78c431cea2dc45bf8b9320be41844c38f331c0641fc79e8b2b19a541165038dfd20ca37bc9ef8a5314c2412454b8dc514d229dc406880f1eea2a345518e091bea520c4cb8df926164f7452e928b153e381c97d942f166a2d04827929714e62ec48468353069e101c4088b870f72308c4098b2116524e1c59e93db20ae1fbc621880b1da6286481b9045101e3b4c27a8a19102600e48e68811011e05f43f78c430fd61fb45038dfd20ca37bc9ef8a5314c2412454b8dc514d229dc4068f75151a2a8c7048df51bf24c2c9ee8a5d25162a7c70392fb166a2d048278a7316424e1c9ed905716522cf43118bb1080e2e1c61190af26f220343e8880f1da613d450c881300724734408808f02fa1fbc62187eb0fda281c6fe90651bde4f7c5298a6120922a5c6e28a6914ee3dd45468aa31c1237d46fc930b27ba29749458a9f1c0e4bec59a8b41209e29cc590938727b6415c5948b3d0c462ec42038b87184612642ae90b7130e3ccca338e0327c241fc5c08f3d1726420482f909525ae369c9e98b7116f62e3c7ca851b0236047c9c78e151dae1e4c8088cb5239e1b9484c86cd22463efc7db8ff901d2333c39891931fb93e565b8880d101e157424c91cd1022023c0be8b351eea29a45298e511f2a12849fc90852606421c9548ded213e2fe4845839f282e4dea7cacf4d101e157427a8f9525da3a2436786d50e8e165c6b3917b0c994de66de92cf271e360423c8ed70f264c1c29b8f4d0b6a3e647b4815d20b23854805901104e22dc45bf8b9317524b5c6d389871e66519c70193e120fe2dec79e8b8f21022e949548ded213e2fe48458337210e04d484281470a964862822cbf31cea0e7c5b88ed516fe2e4c82f90612756451475d8e0320fe3cf4822908127c22dec84a8b8f25ae498c84f8bf7255245b45d293792109334e59e8b5327c22dec84a8b8f25ae498c84f8bf7255245b45d2908522fa505c91f9082a5bf1ba499f8dbd093242fc96f825110fa40429d5cb8724b248645d48b5325ae4f849318b7b2756427a8e7cee91ace1b2c76c8d7f1c7b11d429b53d384a24c541399010a85f423494b8353080e0bd4a1f91f1101551161a18851067d4df69be909ea65b20440478039265a51040ae920ca0fb027c83e526ba4d635f2a41c80f211a204440687b92876202c0be92970fda1fac45d87ef29064234407880b252e2034a1d835306960d3c40887b9076e13d42de9445285e0994131929127a622ec408817d1c7a1ba440785bd09ea22eca1d877b0a3214546de85cd239e4c24669874726d64804a0a8533099e13243714e3da67e1e4476b8341068604041e99248a85f1ba440785bd0fde22eca1d84071022402c80290dd23fe0574a178e751c7a203c2de90b50dd213d445d817d2876146c3bd85190a2a36f48998d870b9a4c247768d9d19a61d1c65a8f7127fa443a71ed33f25fa44f43c884771dae0d040828e3d1af644cc8f99308a88b423440592970fde20440be834f10265114132826325225182a22c81310220d3c203900502ba057c724944128be0e7ca2254838e023c6ca3f811929061ba48aa8f85283e4d2c977855b09e63a247ff84c90e8e1932a41c7b9101e1c04a3f8811023205f41a78407102600e4a418263244a05048695483a00a47fc40784f50b7a46a43a38ffea8ff485498253d38e2e4f4c75e51f38e8e443aa30c39f27925114a308e16a11b1fdc846500f893a1b2c90f545ba1ba0fd47724f9f873a0fc416781831b31446607580ed22323872846c80b211a205c40687b9102202640be8f9f21861c5440c825f08463864407945b23fe1574a2a90ed201e3af428d8f4d08f236eaa2dca97140e37f483293df14a62984988930b27ba) (ReplayFast.packedGroup 6 0x4a5c91a880f09ea37528a7c4a91ff93a3e40880a11032108c12f90c31c32203c3ef880d0e2e43b474792ed1c8e127424c86ad24d23af48a792c89d1f204405088190846097c8618e19101e1f7c40692d321da4edc86e92ed0d4e3f5a9dac811102e4ed440784f51ba94ed640c842302b24ed29d2c81108464e92a39cf4d25da12a4a394d378dfa470ca3d507f90221f7c355880f28f605640c6907ea5bf1fbc96f880c9f17188c7c552df9022202c0be8819102e420c3dc92df246a203c3ef84f5260234dc4058813073e3d6269bc5ef0df6188c9aa8e670c9a3fb49e784751ada4a0c69a8d37283f440c7fe52dfa52e2062960c62b25814e960ac93a4a0ff4ac48765301902e1f7c2f68717260151ee45d86e2a3e31a8c35293529f1717bc9e65015901e1f7c25585bd09ea48028cace471f7a039c8979233025a04c48ca5275805a4f5493a8eef1b7240528c3d1871bbd520e3a1874124014c4601e8d7ca8870c8c1939467827a20dc09d530ba6164f729f0cb5527c133d62118cf4a1071fdc8415107a20e519a6f7ca53101a42146e38b4916964d6433492269e6303b479853c982fa046c9e44f3186064154722508d9c7e2a226edce571bb541c603590710779420e841908ca28f204c1cf817d28524f24907508d8fde2062841c8112106108c84681592749423640890830846202c04c908d0286451a846d08d21063cc459a8a071bfa41946f793df14a629848248a971b8a20344078f7514d229dc5468aa31c1237d4a218f6b20a64c4498593dd14ba4a2c54f8e0725f62d045ab93db20ae204440586110846097ca418c05080e2e1c1818f8b1cae0d240e38c1323e205740af8f471b0246a44cb91cd28f63ccc58f8e03165241fc59e8f3d16a642049f09085170245b45c9905f212a377c6d390670fde4b7a8f8c81108461fbc8024f8b901a42348418f3128860c0c54b8a5326224c2c9ee8a5d25162a7c7038a69101e520c3dc8f8b0fde18442038c2305de097c408900b21ba310c0af815d14322cd45038dfd20ca37bc9ef8a6120922a5c6e28f7514ee2a345518e091bea3dac82992fb16822d5c9ed9057130e202c2118b87053232e4151807904e22dc45bf8b9320be403c8f88997239a51ec7998b1f1c062ca483f8b3d1e7a2d4c84093e1210a4254843916d1bbe369c8a1903d283e3a3a96fcc231886442460d8c0b24c62fcc73a90bf1a1e472a8d4c7012351507ea0b923ea3e320442de8e791e2338d494c4f8b9022108c12f84070fde4012686c5bd1a19510e84690831022108c12f84070f72204ca2180a10c46202c0be82cd0072503c7df8f8b03d607bc0758f4721c20fac80290ed1e2233ec76b905528a333c47db5443860642329bfc2ef01a60a62798c25f080e20440e680a11e624dfca21944f10154dfe405944f229e44048558f46a29f2044211914ea8cf4154a2250839022420c0ac9297031a43b4047880aa03f4a4480f9248a10742348418e6b17e6519c5038dfd20ca37bc9ef8a5314c2412454b8dc5101a203c7ba8a6914ee2a345518e091bea2ec4a418c05170e308c7b5880b26224c2c9ee8a5d25162a7c70392fb20a24a5c9bf908d29063014534880d101e3dd4a3386e921062a5c529931126164f7452e928b153e381c5038dfd20ca4f7c5308a77151a2a8c70492fb1bde41246e28df51ed6414494b880b060639ac5f98bb1080e20445c38c230fde3e146218e7516e23a446728b35168235847898b1f167a0e7c5958ed51e7a499483f91451c06514475d537f932e3b4c8e68f331c0641fc79e8b2b1e5a2d0c9ed905726fe101c0e68233287e47c29bfcb35167a3c4c3f78c4299cb0c0c4088229046a4774a34920d1c2d420ea3387ef188620345038dfd20ca37bc9ef8a5314c2412454b8dc5101e3dd45348a77151a2a8c7048df51762520c846840710222e1c6118f6b252e202c4c3931126164f7452e928b153e381c97d905121064a5c2038811039a08a411a823323ba023ca1f8ce528be4dfc9665083966a2d045ab93db20ae420c2ec879b0dd218644058d9d102205f43e8880f0f7216f494c87011f0a507c96f86612352322c646811f1cae492472884cb24fe035c0698e791dbe4f0a841c997239a3b4c9dc8a191c0641fc79e8b2b167a2d4c9f08b8106062e4c82f909525ae369c8a192a922da4214841914522d63b745d28b8f27a72dec73a8b70a5bf1ba4408943b1f0a507c26292cf2256361c28d8f48a8cf4234a3383031cd62fcc96f8b3516422a5c4068a5326224c2c9ee8a5d25162a7c7038a071bfa41946f793df14c241246e2880f1eea29a453b8a8d154638246fa92371022520c5d88c05080e308c94b87ef264b310c73a8b712649519e96f8b3516422a5c4068a5326224c2c9ee8a5d25162a7c7038b29167a281c6fe90651bde4f7c53090491b8a203c7ba8a6914ee2a345518e091bea48dc5a0904f14e64e1c9ed9057130e520c405881317622e1c61187ef18864a5ca33908d101e4b7c40587ef252e0c0c408817d0c46204c20387b90b7a4a64380847b2352395c6af8ed327a640a428d811b023e14c470a94411b7140a6409839f1022023c40785bd101a1f4401c817d1f2e515c8ce8e5123fe0cb481480c91b721bb47aa853322ba3c1aa33c997239a3b4c9dc8a191c06519c83f93e11e7a2e048408b9320be))) (q (q (ReplayFast.packedGroup 6 0x17643cd86e10dae1b4436f87eb0fda36747c092470f3617646ce880d25061f44408817d0132481c845912f27221a8485b90eb1de5491e7e99247225e0b2c7bc8d450d7244142da8e589cdf202c7d4927d25be4a5ca2a851b0f361ee430c8e6f0f22430c6f64e1188fa14da875d0eb1c4937d61a8834f200934864428f9aa62b360c9484fa9a4fa4b7c84192971f524a5c84192df24fa1fbc45d880b101a1f44408817d0f3617643748d9d0fda1fac3dc8ed3011e4c540ae8f8101da03ac690851b0a3239447a691051bea38443508e251e0e45da6fac811011e05f47288f4d220a42fc74d91cb22ee361c83e8f489a4320448ff880d0fa205f43cd85d90dd236743dc93912186348416b8df51c220ff41e886a1216e4b447128f7b22ed34863e885d90f3642fc84993951de61adc35c86e9268a11e4690940f0c894c56769881102fa023c40687d10f3617643748d9d1f3243847a6939121864c5485f9093272a3bcc35b934508f2348478286449f531fbc45d880b0f36176437490e91f462034408817d0f72023c9b28fa923fe491c24c849d238e1e1c28d85191b7a3fbc72885df1e9a44146bf51c7a6ca1ba43cd87b927221c448e393369f5320440be808f0f363e5c90690e1023e4e448618e16a48f20343e886a1216e1aec923540f9cb216d4782527d8fee49f27dec3f31f795146409839b28a14e966fc9036a4fb202c93e881110264e940af815d241e503a9d2d27d274a203c40592971f5220440be809910260b3401c92df21065154876811f0c461bec84d946f214e360c40692cf2592165c35d84a5225e52047f0546fa4fa4a5c96f87ef1bd9463e5a0935996ae4f7a6f6c25f1bd9427e59a8b211026512c91b8b41209e3a4482c906125ee2ca47968b3d27be2e4c5d492d724c6427c5fb92a9174a2e3c5bd92a727c22d245a59359210219a4121918f28dd49f696f8303210649f440592df252e47daa40c0ef1f7d47de37d88bb21362cd450393a11c0a1fdc408817d102600e454b87ef17622c847b987b9184637f48328de51da6473404792351432203c534903727ba298c8248a771c0245a4a2592371682413c8fb880d14a61f447ba8a5d251629cc97b938716524f6c59e94810df63dbc23d84ab287616f48d792071bc6134aa40c99729020d4438684f50fbe17bc8d58df5199a4d54326875d271e472c23a8e250e4e4a0c6989396a903261c5298a1918862c844098f331c064eb484093e11ff6520482d8ba925ae369c8a192a9174a51dc5be8deea3ef1fdc408817d011e3e5c906811f23ed37be8448b71080e37d2a3bcb211026281c84294771bdd4c568ec931504ee3e6a93ec7f725be204c4058811252e49f40af932ca4fb1fdc94b880b1022204c96f927d20fa023c90691f69e0f41f4783508b90220264166817d0072146c8708e5102ba0314063920f22b609a41634fa99022026440982cd1f513a3e8818ff89f5307947d4821d043e0b1c8ee8e8e9bdb101c8024f01901a294c7ba8f00a4d70ae4158926a9f033f0c7df90911c8e3e028c9c6fb26a1333e03980e0a39f205c3ef85ef26a53ef6405827504ee0fbc8fd8fbc996b2e545d44d979e3e39643e687d71b2d3cc607380eb01d23cc29cac6e9272a3e5644a8fdea9032e545bd84071bea2dc2a1ed43d14554de69488e3a9edf16f426684c3238613bc9834f07a502384c6bc5057945650545164df590160b5c8ec8fc104ee402a93ec30325bd4c2613491a4a593342c68392c8a627323c64893129a2318546889308a6572054379932a99173234645927ca097412c6fa4dc59b8a37d2826d04b209938066e2904c9ccb399470053dba7b6415a7fdd3db17014f7e9ed8b7e9b6736cc9ef5065a0ca4f7a704caa51c114f7651b93dca033103c40b87e10822203a8aed15d101d45368a69018a81f108ca075185a30a3fea6fbcdf710313bae7758818a3a34bac8e8500fa01e2052669ccd31029447e88f8812a74705649d15235a46a2042687cd0b1a1d510631781fea3134a8c2d8543b8d0a50ea7cfc4191f3d4d962ad9364a7174e2c40b516da2da4622999cebd266541f608f907ca66735ec96794650ab6041499950298d7a3f2288cc0eb01da47ec88c905506de511290ed1fb243950c640b87df28613cf60dc8fdaa1e712a4879523ba4763cf297ad2f5182533b63b28c14a5bf1fdc96f53d1a7a2205a703ca89205542368469356a05f40bc70352dfa5be202c76987ef10313e967e888b91f493ace86e94449a473e747cd517987ea4a6aa18d1752861507e33084750cb13336408851b268f36f471d84a925d950d6a1a9346a8e7355c7f6507f9976375a8a7cebb1bfd51e637d93549d1f09ac13493b5a5223d226eac811031a056487652df8fde4b7c40b90830f7237549da880b1032097c4088423218638644068619101e13d43ef86e91d1e47fca3c85ef0df64d548858ebd1e3e453a6eac81925be204440b90830f721ba4405817d1baa430c38c871720fe4a5c40c507f901a34dc047923520fe203c27a94730f0e1fac3f68817101e13d440886ad0daa4bb4900928321da16d475e91ff199a43aca0f5473a8f651cc8768e3b25ce45e403c84a91d7a348c75982f528be089c92e5179a106203c8ff881709ea203430c87b91ffa36b42cb917919da20626eac8112106202c0be8819102e) (ReplayFast.packedGroup 6 0x416c5959061167a4a9c5bd8b9517524b5c9318f39069645542f787df1bea51949aa8ccd23fe041486f9332a85349f49c092df06063b5494b8f9f0fee20440be809928521fdc408809902fa49f49c092df21064a5c65183b5075242841d483b5102202640be8f9f0606203443981f7043607cc88082c3057e3d249fb8f9926ea05f4181880d0312465488c91072052487a850d0a106064c24408809902fa09ac15e929128aa40bc1e9802d23ae32ec72250a19a0a42847cc4ca3a702186437487f7102202640be927d25be20344079083252e1bec651933721aa09ac13492912576515286ad27d27024b7c406880f252e420c3fb86e90c321bec65193370b2a204404c817d21aa203c40693812106204496f8303252e4414737855f1bd950a6409942903de07ac01c82cd2792483c7a394511f6e3e640c48cfb220e446412082450176017c6be50a19f3e0c0c95a82c90312441a682c30326120ea41da881101323e7c0af8f47252247746688231220e341498d537586064dd41a390a0a1ab0c0c4068fd110223b547a690ed1c7647fc0af929126323f6c1a49465020a04b470f8ff8a66f45dc4088099060620343dc8d451e12362c135826904ae4a4474d902f21ba4f547224ca38df618648bb86e910220264181880d101e1ee416182bf05823f447848ca309d20c0c4068595102205f476a8f4d21da38ec8ff851b232a3fe40828d51068214dc1b09336994744147378ca30abe4eda99bc47d1c3a3a5a651cd190df61ba4408809902fa203c18191051cde5154870855b0aba4b1c6bd85cd232a3b92784c303101a3f4474d8d4507ea12742cb833d27ae04142af8f0899a3204404c817d1ca240bc668916299430f4c621944506963ce27afc4a926654a0e03780e0a703501c1d79432a80f501ca1987f727024a0c4055381a7020eb437d860f0fee20347af92971942202c93e8309072a20344078597093a4e0425286bb1fc2362c1d687f70df6183c651881102421ba47af929702fa32ac0829337102205f4090839506120af4162945521aa0f4c7225337a66e4b6495887eb0fda3d3481191ff07a643bc7fb94451ab60d946cb86af0cad32866a2880b1022023c6505381a8661fdc9c0928310154e0693e83ab074a328c43d82630fee2044090839506124a5c405817d270248947a68f31011e3e5c1c18f4907a639e401691b927aa511472280791f8603541a48cbea70349f45f98ca304be2ec41288b71075a3dac59a8309072a20344078f75140e37f48328a5314c229a453b8a8d1bca41243fb8a972896412c8298e91170e3b5492c905920c2183c735887b04c6204409086e9143228847af929702fa48947a68383274240dc9ee8a5d25164bdc97d8b4116ae4f7c5c98ba925ae498c834938123523e149f98e570f1e3d246c59274a70320440be8309101a203c7ba8a691cd60eb41288b7104be2ec45c38121152e294c5f98997239a023c7cb8f3327020f4c7018c43288a4eb49a793e499471fdc93e9297194650cc8a492831015452637d860f072a2034374880f229220441ca880d2002202c81191a123fe3d3488291bea2931b8c95891491942202a8a4c309101a3f441d68f5f229235141fa849d0b2e0cf49eb81050abe3fe2650c811204646847a69104a7e711ec9f94ca3a8661fdc1c19297102249f4405812124e605f491287ef02fa101c1d583a502420e5418493d7200a50741f8816b005a46e49368cd101aa328c650526799a6403c6bf51bf901e0c247af83ad1fa2183c37d91491a8a0fd48df90ee9f27154c29953f78f924fda8a4d42b1c6a45227e8d0dd0f924f5a692cd251fa140be4088f4728a938fe3e8942aa05740ac71f902ea6a338248254fb99cae1a8c1514ff3a1de3512a15c49d285545268a486e91fe53e068ab8d6b1d6949ae159926aa4fb49f47c083af2865377e5d28ddea56b024495a530da5f62d02921cba71bbd3e0693e8f8110161fdc941d3a310213e063fb8f809cdf203c27485951cdd3e067c0880d10164a0c93e929728662044090945502be057484e9243013205f49868fb91e913e0693e8fbd286549a670a92689f7300b47dc80c51f013ef6406880f10164a0c93e92971f7a0eb430788830fa217647af8121024a04741c0851b102216dc2ac935123263e4c17b92a3080e38549868d7924ce01cca1f8cc11cae1fcc8029003196609c491993952126512423a8cb69f7b1fdc93e83831f7a49f4941880f101a202c408817d0c1e220c3e886e90bb23d7c94b90bf21260dec3cd90eb1b3a361c3888d0f219a04dc09c92251cae50547a6840702020cb49248db902be3de42994f61840e08147b04d459c6a351488b4f078d6e441471a8d7f1a8b11d48a44fbd9016204493e83ab074a220c94b840704a21fbc0478fbd20053de623e915aa1d720449678d81261a023c7a4508b912e3a227f9c4751d3535266a48d411fe63a2480c91ff1ded481e6978536a507501c93e4d179bfe42328d6d1ad216e4a8c7238f609c1711d43379148999f022c6674e659cca382a8e7c81709ea473a755c8171d56345a923c4eb1fd951c65908813254e4f845a48b4b28e2420293ec7f724f939be74488971a9d3ea62a38549104949f694b927d101e20446ea808f101549f693e90830f724a5c7d4880b1cde204440693650fa2057c8ff817d0132)) (q (ReplayFast.packedGroup 6 0x9c48ed52738d0a1a046de86830d0e20440be8383070a49cca0e92251b0247747a68da908fa390a758cfbd0d0620627acc6870d063d62892d1252395464e40684e90b2a14dc6a88ff89eb3101c802941d02be0574724531f9e9a4c7c87654299656466675d8f00a69f36f4602934f1d7a4664999532f94ba4a2a7decfbd28664b7a7f9ce250aa23d5a7decfbd1fe64cbc409839f2852202a997d32f1fe64a5c7de8f591016464c3fb885110221fbc758880d101602640be830321ba51141a38e1b2016057c0ae82c3057a09a47149291005a3b2465d8eee9d63203c997880d252e3ac476b86192856501c783881102ba202c7238d53057a47947144d5390221ee46a9881102be1b5c04c817d060635146c691051e9a39440989291232a387c15f93189e0f47fc408815f0fda1fac36b880b013205f49978f9f0c321ba418192970f723c1c9848811252e1ee41e98d531e0d4c261da9309220251147a392911a0a00b466882bd251a3efaa03c3031bd9354e8808d049e0f3f5c35c880d285645dc7838d4521ca16d47fc8f571cb2354c6a88d949d630c0c12b83f51d620d1ca22530983e64c227f9c80f1eb246d4406532fa4fa4cba7decfbd28664b7a7decfbd1015339678090809f7b1fdc7de929719c93ef67de8ff3280e1fbc40c4ff38fde22ec7f94ce58fea20627f9c81923260e7c58f8a97140e37f450c8a211eb24e8481b93dd101e29a48328a6314ee45a4a2592371bca41247008811011e0c0c0be8ff319ca20627f9cff323fe3abc906811f1c2d3fce1cf88131ed6414437d8811011e1ba458f839d073220641818c2317e605f454b87b917623dcc5348b3516822d5c9ed8ff3023e04c40958a2b1d764d5c97b8b29167a4a9c7fd905b20c23c04840908516fa3284a0e881910221ee4a20820104063cbc6f0906f077a34042018cfb1f32057c7a38cd91d620b8c83f4ff3966a310c40c8bf3102205f454b880f1ca23d344068a531fe6297471687df25164bdc5948b3d254e3fec82d90611e72498c96b8ba927a62e5283fd07f1f813fce7378ff29f7b3ef49974d639fca358c6ac8d7e9eb3420ca0387ef10313c065348f01101d3b6e2518e88a327464c76d8f5899430c0c5f98b9517524b5c9318ca1241a385a76dd3811db6204404792df23264a5c3f78ce49db74e04a1486e91db6420a8c9c80f24fa4e0496f8303101a3dd45348a071bfa41945298a6114ee2a346f29047143228848419429274240dc9ee8a5d251638248258a7317623dcc3dc8c2317e64a5c59a86230df6464c4098b21007248dc5a0904f0fee204454b93c925ee4e1c59493db167a51c47fd905b20c23eec9c09083101e50a493e92df101a4a5c50c8a07274240dc5298dfd14424f7452e928b1eea29a48328a6114ee2a347048de5208e412c8c9881300721fdc408808f17e62ec47b98b21246e2cd45a0904f14e62a5c9c393db25ee2ca459e94711ff6416c83093c902fa3f446fa91d916e137d64088bb118462fcc5bd8b9517524b5c9318ca11e96047c70a4fd1a702420c40794290f7249f496f8303101a4a5c50c8a07274240dc5298dfd14424f7452e928b1eea29a48328a6114ee2a347048de5208e412c8c9881300721fdc408808f02fa188c7e88df505ae4dd47a98fb7225e47fc0828e0b267a3a3a6fad29724fa4e0496f8303101a3f44841880f2852286450393a1206e294c6fe8a2127ba29749458f7514d241945308a77151a38246f290472096464c3fb8811011e2fcc5d88f73164248dc59a8b41209e29cc54b938727b64bdc5948b3d28e23fec82d906102fa308c5b88b7b172a2ea496b92631bea47fc0af93c5220a3d3471d851b2522361c7af87ef18853d7e4078f390fbe36b43538f5ea78b4e0484187b9101e49f496f83031daa2034a1492971432281c9d0903714a637f451093dd14ba4a2c7ba8a6920ca298453b8a8d1c123794823904b2326204c3fb8811011e2fcc5d88f73166a2c8491b8b4114e62a5c9c392f716522cf4a388ffb16e22dec5ca8ba925ae498c82793db20b6418437d8623184647fc0af93c50a364a440b48d8721f6227c87a8e251ebe3ce43f78c42a1f71bec31190fb1e62203c94a8e6108fa3b32798cf390fde310a9e2c811011e05f401c86230606203476a87b91ca24f1409c914b19f6041467983bd1e620efc7aa8f351ff24d147129103272e359488a4df58fde37d27ddcf5b1f760b5c3f78b7118862dec5ca8ba925ae498c79c85ef26ee4774903ce152839328618183dd194137d66218df51e713d7e37d87b9069617bc3ef93551ebe1aca87ad0f508ea481a9a2cd890aa605428c9cb351762308c8c993451ed61fbc4088a972562414c0be92f725f62d045ab93db1e12098c61192b1102205f47848c4304a220440be92b1152e3dac37486fb0c462cd44078303101a3dd45298a691ee61ee46118bf316e24f7c82d906119d645142748ebb1c064eb45958b3d254e2dec5ca8ba925ae498c79c834b22aa17bc3ef944526aa33341e99333262a3d2a675c81102fa45dc181880d0f723a6c88b8e2521ba22546758d8b0b2e1294965815f1e8e39147f09291005a03ec7288fc319f641c46eb4f0998862a5c7b5862322ee1ba437d8b35101e0c0c4068f7514a629a47b987b917e63f4478493d7228a165427483f51d762dc470193df275a) (ReplayFast.packedGroup 6 0x4a2c97b92fb1bca411c8258b351682413c5398c230d06310c33c8b871806205c9c78bf3270e203c4068f7514d2281c6fe906514a6298453b8a8d289628846fc903727ba297494592f725f63794823904b166a2d048278b871ed636145ab880b130e4f6c01c91cd011e48e47808b2b167a41cc9538c13182a3fec1ba83730ede2e4c70e905f21224eaa9c3cb2116524e1c59e93db28e23fec5c9905f212a418496b8ee124c64aa4605916d20da442460d8c13182a1db41ba83730ede48646ae90851d763392a34c81120fa51a440890ed011e202a9d5d06116e24eaa9c7c8170c460e7c40686830d0a1a0434384f50e1a4b3c3e8938f1d561b6c3698d8108f21ca439a90f51f3a14dc6db8fe528ea3c7480c8ff91e2e400c24e92a3066e505409a53339f7a4ccc36e8bb0a6673ef475888170f6e204454b8f2d1b9a4664a2f93330d061a14343907d101e205c3db8cef1b7551a60ae815f1c9251a2999c80f102e13d429c8d271b7620347ba8a69140e37f48328a5314c229dc5468de5208e512c8258c230d06310c33c8b870d0a1a043438c031432288459a93050c4611e44cb839f1d7a4b3c99993311bf24e4467d8bf3020a354481b86d320323b749ee939914ba057c94592f725f62d04827925b213e2dc46fb811f28ae202a92dd019170e3dac31a90bd16ae195c68d93db0e7e496c60a8ce920e63574a14545f9022517c7a691471015517e8cc839710223ef47968eb1102e1edc4078dbb10164d9c082847926631a146d48ebd284946666e69297233136160be880a99f7203c40b84f51a4e358e7b38d631ffd46667de8dcd2332204467d8f4d1eb208a46c2933128bd33ee67d8fbd2332203c6e68f2d10223ac440b87b71b76205c34287c3101e1a1ca08811f19dd5046407880d0cf21a1434087c30d0e0bd440b87b709ea08a411684790c963af49c891311cfa3b5c9cc8cb9266651a4a08924e9f5b07cc86d5331861a4a426c2c811045236146c09469266136167ac8687102236a46c28fad013e4acc7ce8cf89f5b204471d817d101533be11484790c9651a475e9131273133ee8cc8875102204847de8dcd0d0e3cb475888170f6e203c1be880b1e4e05f49128f4d1b7611f48ee8f471f2d466658f8a97101a294c5038dfd1432288475888170f6e203c7969305132e37e481b93dd14ba4a2c97b8b291eea29a48328a6114ee2a34a259237166a2d044098f6b16ae37948238e0120a24f6c7de86790d062e1c62191991f7a1a143408eb1102e1edc4078f2d260a20346e68687102213d4090837d07060dec405808f2342452c7a68cfb1b7614e423e847926de47749998da91d7a4b3c7a48cef1f5a3f6c1f890552886337c88c82eb028e4a0c6be519998464cfc5f991990dba2ec28ccc8131ed62d5c59a8b3d254e3fec5c9905f212a418c58f8c03102e4b5c8398ee118263054954876d06e645b46ae91992415451e04791a09b9b3ef434188189e5b3ef428c85151b513d66408815f013a43b2905cb351ed637ea731c80f102e1f6c27a8e632416349c6b1cd3f1ac53a163328e849d631fdc7584d619a263b72758cfbd1d6247fc6b086870f8a101c94b93989ac33ef434188189d633ac41818eb1252e3ac47de84070d061a1c4088d611026202c802815f1eb23cb45d88dcd228d3cb654b8a071bfa286451093a1206e4f744078a6920ca298c53b91692896358459092371f7a3ac43438679080e1a0c4068a5314ba4a2c97b8b291e5a3794824904b1686413c9ed8f751016204440992731846401480590dd18861a043428dbd170e1ee459a8b3d28e23fec5c9905f212a4b5c6d391cb17e639ac73a839f264a2dc476a934f2756427c23c91930d1a2e728e5c80d0d021a146de86230cf2202c40980391022203c8e587eb0db61b4c23c8db726aa19446968d5f1bb2440c235907920ea41dc2d98ddb09ea4c1488887470b6a3ff48c48f7d1fb1358675892971f7a1b7475883031ac23ac440588111f7a3d645038dfd143228849d0903727ba203c534906514c629dc8b48de520922a5ca25904b1ed63ef475886870cf2101c341880d14a6297494592f725f6414440588111ac249cc6118c430d021a146de8bb10c2205f43dc8b3516822d5c9ed8f8d17e639ac73a839f16e23b547898b3d16563c0475d91cd228a3ccc9328997180a1c04a3f4f139ed62d5c9ef8b871726417c8308407101a402c86e8c23188636f43dc8f1327564d3c6c08479283a3d848c94f59845208d48ee8f589ec3391c7b04f8da25611e436d86d31f1a18dc3284d619d624a5c6b086dd1f7935867588303140e37f450c8a21274240dc9ee880f14d241945318a7722d237948248a972896412c58f92371ed641447588fbd0cf2101c3418c43170e1a143408bb10d0e202c40887b9201640144068a531eea297494592f716523cb49ed8dbd24e6308c6b08c231b7a203486e8f6b080e2e1c3748b1f152e20443dc85d9267e379c892865b19f2071c59a8b3d254e3fec5c9905f212a4b5c6d39143255245b484290811e023aec8088e4320ad35865f98e6b1cea2dc49ef8b9320be41846b08b35045208d48ee941c9ac3281c6fe8a191442261c9d0903727ba29745c3880f14d241945318a7722d23794824944b2096202c59e8d61254e30145bd9095260a2e3c96b899724c64734981937c9c87))))) (q (q (q (ReplayFast.packedGroup 6 0x47866d284f525bb4b748f052bfa686227c95f52a3a54616b47cc4f6188523992a0ec2ef01bd51fe5cd86c31739433e074804101c941d62de847b20ea433c9188816a0eb11ec2de907499c70a9c6719083102949960908ea49e673d1c2109022a353188c8d450798c4641e27ebd0dd1fad3c4e50c8f8f1bb13e36915944a9fb31fbc40c4ca7874a0eac4114ed586023b52652cca5194e04e28f1d1e31c053df66498c8d10320c5470b53558bde1ecc9aa536d82fe106c1d1936ca0a309446bc8f4724dd413e8279051277e2d028c4ca53245541de9d0930b0fee4cba7b1cd791c2a3d8a982c7b326094ec617a807703864ec281bd3a1206d3b167628fdea0eb12ac38184d2a8fb51f44094ec5a12e3b1293ecda924f94cbe4088a97265e4bda83cd1a90f62357c94c4dd99442511a704d44b1c124cbc54a4da1902a36847e64fc18afe1604298511f902607c488f4eb5902a3ad43768fc09a5b061c0c788229fd3205c7f488c31fd9464e40c8407060639d28f5c1e723d54d3e53b8a8ca64b1dc43b98824a66b13a499a51cb9022202c04b8819102e025485384071ce9475640c825123a94ace40c8159256549ce80c9119902e1c343d78fe4a3031ec496a535ba6b64602746ce8d10313a2e40c8e1910f63a2a66fc1c3215933e66bf9103094a1642959c81908123a2a927c7a90f264e42a08c08f101545e68bc88189c5f0fd471751eb872647aa851c81305ae00e48515429835a3eb284fc815049a434292dc1a71e79330e0d38cc299ef03fc67b5425820635f287fd0ff2849489e9d693bda77a489a6a8c817075a0c447ae53319f3a35e470a90db8356436a717c4071c5d3a362038e8c9a7f3ffc69f8f669b7740643ec9398a74f35fc8cb8d290a6d4b6e23292daa44f3dd4913880f1b124e9c6be4e2188e2150471052478ede491a6cdc49d1fc1494638b92509a033d340c8913ca827129435d86b2a3034604a09923e9a07340c6808f7b1b353fae7f5881699df1eb47788790a65f05644068a53265d36660c08d989ca33d342db8e509d87203c80c84071d8648027e7c15d1f9d3c5e37391229e3b203c3ef8cfa9d0f20647a38e869b6f20647a38d2099cb15146e74fc19fba391c7e04ebb8f5e372a842c81125223d2a90ccc9b243144267a68191219d472612691c89a4320646908ef6a0db14447805353a032101c9a94eb78ba6191269dc8151d6a34ec75b52b584ae4ad28b6c0312339344623e847b031a03626d9cdb3145641946fe8a0710b628b279fc817081e1f927abcf5710293d3e7a78814a05740ac4064f959f2a205291cd2391e7d3d464608f509ad31f446b452118612430c18192111d254ebe3d893aea0e7048483953938abe15649c950f38cfe43caa15d42b102937b66f688189c7f38fc40a52518cf649429e1d3c310293a2e40c8e8b20093fd67fa880ea013018c804511d84ca057c04a911ca117203c8458ffe9e4f098c7934d0b9a16344264ccc99192a48fa64dcc9f193648fa770c5111e1d4e569ca88149e4340647905095a10e4aa2847c0e7211d394e23c87b11ca54c86861830906064c848fe526f80c249ba80bc1c7202d51c607784d299630e5c9a0513fa27e32c47e552e1a5c235e29d8cc93191a385420582989e23183c7884f9ba52e1fbc7cd4f018e1a3c02722cd7d035e39126c8c80b006a03a47df531199ba4c448af52a9974e4aa2935c2b724d54a0e0739282a62701cc9894cc7998e36427abcf5727614eae40985d91d03204c3cd8e80a4270e549094dc39026183c7a0505f8352417aa34d4690ce2370a82fce4921b53c9e18d8f269977202c16b8cbaa0e7146c780c7af272145a64088eed21da057c9bc522b94ba48ac53c9168a6f320440be93789b0b326c64a806f1c720a7a8e7c8170f66473a846c6fb0c4617bc3265009855601bc07390089973073465c4f3fa7424104510944714be3cfc846880ca56b0b2c95a4d3b9a76350490f502ba05a40aa91dca6b247548f64cb91cd2479482e58f920aa70f4a743418407200542fe40a8685217d4e3e168880aa09738e47e6528b872e47b29cdd39b1a1e35eaa34d1230ce6370a96dc8130f4a4b6a956ce1d00f24ab299dd33b06793aa640986111d513eb612e8fac9e5b3a4482c4f4f9e9e3e026d1c0791b453e5674d8e251f2946661928fb2a26f44dc4094cc9902e101c6644f519ea23bca8f0c817080e47827a7c813117a1a146d48ec71e9d366e2028d9a99db33b4609545f85da0b1a68bca5314ba345c4065333a52e1fc440c4feb9fd6228c73e518fa46e463a8dac8170e1a3aaaa19c079216742cc4074fbd8fee3ef4a198ed3101550ce407880d1f7a50cc1d791b49f4747fc87651b5903246d43419082a8673ef4a198ed310153ac65ab93daa86720643419432a5bf4eb47ba880ca86750cc96f5033901a40cc7584d399ed62c82758cf752759373624e8ff89f7b3ef46e68683252e20626e6cdcd101e3ac42ac880c9d63203c4068eb11f7a373469c86811b7a156c6d491ff101e204440b87b709ea11e42988f4d21da023c40552dba5b63e8a731c8170e2a398a6e6c7f71b9a4a5c7de93330dba2ec2999d3331b9a3d347ac8a9728be3ef48cc8f2d10223ac440b87b728d2203c4068f7514d2281c6fe906514a6298453b8a8d2896286451085bd132e37e481b93dd14ba) (q (ReplayFast.packedGroup 6 0x3adc6bf531da82a4c72a05cb352816371a957ce6b255d4e0e95592a922fa4e0c8434e5b89ea1ecc23d85bd1cb53e4e23a8f929e274104789524b8b36492a9adcdb324753b4e76987ef103134169058d04a77b4ef49ad53b9932e47349dc54138cf2504a83fd3c9266133669d9931998464c62837c5eb28593b4e3fb8ed2a50b470c94254138fbe504a836c79d20d9378633c8f949e6f308c79b4f2f98363772691c3f51a453e6e1fa830d1f354766707802d23b151067908ff8994314ac7545357859a483c1634d2187ea383c69054138bde1beca09528d98064ecaa1cc595287133466c0941aa5c3383c9704d05a10e40f2929c3f524a54c263d88d44a4bb0bd414b925ca2ff45fc6ec4c97971e325c9475319a07e306c7328f3727c5465683592631cd6300a67ecbf719f941a659a90531a7248da81ecba52079498e931906899fb498c6065269972a2eaa82ecb9320b9411e5c98baa9bcb379482350499bca412281fcc43207d3a9e6218ea6a7c7310c9f14c89991249a27f9c6b51fe53b6e76d880ea66709449995407a80e2062855c263215547ae18091ea99ff33fc67e4d99883a36629dcce052771337e0f18cde9f9f046c7e75203a4063492702d3a11c0947963d691fc9aa7463489c52f189524ae29e0ce9120b54c0e1cf93029c1300ec754511f902606cc88f4d9987220fe416d8d989b87204c3d08dc29e831e848c68f40a31f2c7c4098b351ed6463a6e1c8130dd2370a77ec98724794d6e9ad93ac9d4720641288ea2a5f30cc418f9002a8ff3be4a3f8fa925f1349659a930d1a493ec61908fb09ebb205c1818f5c993b3ef484b8d9ca53f2cac59e929ea81734e4a054c9f993e327477e4c979a2634549fc4d1b9a3634749fc4c95992a325c77e4d25a6b234e49df504fa09e204a694cd291a49462683291891c113b2e1288e391d953b6e2cb8edaa147204c01c82d70366428c43893c0a50b4a149784db19a3e36c2763cda91d8d4bc69788d7aa8e74f845bd52579442495a6a6cd4d28e53c1e2cb84a12165417e1288c93061a417a674cce92889453e9538ffa9fe3205416b80611fe1480e9869202a77f2ca49df5401a802453aa14c30d2851501e203830320054efe96f93be9c0f479c703503b861e40ea764ce2307153f2e40a81b307ea3f2a7f8c81503660fd47f84e2982be05747c853df902e101c8538fb2a433380c9d68b21102637ec90c8dc6a4074d6490193dea6fb19e474d530383660862846c7ad21194cce1ff83ef2015390e91d8a55245540ae594902a9eff1e143bb8f7ea32f11f48cb504d853621ec1505351a20a33e2993c15f24593cee5958f3aa5431a1c3419004a25b380c8f3912d2879392e4088e4b10b23e6265cc40719713bf677e92a09e274e847898a069f1b28647c6535ba6b6479a9dfd35927be4efc59e53dd808a374a703ce0723053b1e76391911af53b8e0ac8ee2a88f1084184838a9b57041427383f51b553ba640a8da91dd14fee40b8fed248e4fea9d0d3a1288e4f749939036a5ef294c406938525ee3dd453591e6a84f35fc8589426a10348fc8f35257a2fe511a665d17f23cd32c66588ccb24ad3f7640a87d11fb9465e0248530a5b74b6c4095045880e07348224ff38d723ea47f94f879f0e465a68bd03723cd37460248dd09d0b3a14881504f8bb21ba47e9530b8df61a2c3594d458df635127dac1af1f6946ee31191ba9f1b450c51093dd1e26281c9d24df19be23e326ffcdff20ca412491d930aa7bf2d649ef4ffb96b23fea9edcb5927b54bee97d904ea5bf4bec5a15237a46e413a815d23716854bde54592f69b6736cc5304d039b66298a6f2cdb31bc941968328a629bff41946f253b9a77237fa701d3b91c0538169dc8a5ea7434e847025041a7424102893d127102d3c7678e8816a157324485550ffa85a43fa82fcc9120bd33f667e8d02a66339249985239a47240aa718c5e51c613c0e78188149deb3bd440b50db83c6436a717c2511c5d423e847880a9f9f0c3c7e75247a48e205a761c40b1d8549be129926ea28f451c4084fdb894a3f6a9eac09f03e204a49ea536d85aa4db2928c61724a143ce2ae90f2a5331ec494c4f8da0923e32932c17d24c9379e6f38a9725be298c6e2944b14a648aa985d44b1b893e367c68dc49e171ec47854df9940e37f48328df926164b7c4c393b91a2e42049a85411a82241347218a071bfa41945298a6124564e8498554119c86281c6fe90651bca41245298a609c87390c83293a12081390e6f28a5314c24124700904d24562a5454b880d2476390c40c815927424104789818b02fa0464a08933302f1390e3f98a96a28737e4820508194c6297c7b6523b901e29a47ba934e9b97039c03180baa5bf3794531904899bf093c66f50aba14e42aa816d02d25bd482e9058812a6871ecc9a18dcb1afd4b7e96f923a9f4b3e944094e99902a363464b8d7f28923a6297fce591d9e195a73dc6831cf54cee99d8d7c9e071f44781504b902a09448254ef5880e3bd2a0dd41b103135163078d449fb712742cb86bb1fc146668cc8fdaa53f4a7c9534ee3a52e3b8a93cd279102d4a7694e92ff103143fe6bd84df21fd4f8695393e1277e4202731c8170f5e398a892c2f51ec53c3e3868f0ea17b1d143a386569c6f38d471b87b308ea42f2750c7011d41379e83293a12081) (ReplayFast.packedGroup 6 0x4e52798cf311ed13b8e769817d1d76368e0478e509ce316d47384e959b5a389273fc8150ff21fbc73f881907ea3a5273fc7ef102a39fc6d18b35163e3b8c3fb8a971da628644078f7514d2379470088131ed6414c3f788190fda1fac3fc861916e620545f98bb11e36265c0478f8d24ae390ca25918f19f22e1c94a8e9f1d22418c96b931525562e3c9479183265e4c4c7cd4e7fa326205a7cdcf9b21093c6e40784f50f6216f498287011e364854253855d1d11368e40a87ef1b46205477187ef10320fd458f8e7f132e023c67c82511e96047c08d905119220c340d68f9b24ee37dc7e68169050a3f427a5cbf317621fdc54b8ed31432203c7ba8a691bca380492b8f8d1c86512c91b8b73170e205474f8f2d20c21fbc40c87f9011e47347a58a53265e4efc94a92d7262a4aac5c79363275a261c8f14da3a326205a691c08f103243b46918da325d9383e08d811f1c1e1ebc1fa8e93242204bc09992d3067a06b47a34cf982fa023c40a87ef10320fd4769919304a23d9c08f811b20a232440d68df7050e3f327b3c80f26021f7c27a87af0fee1fe47a58e5123fe353c7b391131ac633e435884a90eee4f3c7f48db1260d39fe4078ed31cfe146c9824e7f9dc61fe440a88130fde20644078e7f273f05f43f788191da609448c9880f0b7a13d43d783f50ff2460423d85190f0e14cc9cf85e50bd64e0ca168db7280600b49fe90d2a73f1c0423d880f0b7a1ebc40c861922624e7ca0f8feb1dee196c6ab91ff281939fe12885bd0f5e18648628e931d7a39fc2538ec29dc72054771939299cf2e1c74f8ce69dc71fbc7718818a72710a440a8ed3101e1fbc40c83f506121fdc3c7878904a2464c73a939320323d7c7a69146a79b183c9e685bd218a11ec77d85e9250a4dc2854c819061204a409383891c1e42a47434ea1a3863a82954ca19140e4aa264fd29f251e327c68d93bca5534aac9548b9b173a45f484386cb287a4f9aa02cf4d1ebd4f4ea1d93d3259d374ea36929ea09336cc82452f79a064122820d0411a05495e92b8d02a803500497b4ef18a2a3bc490a53d38f5e4f4a939ce1524e641ca6b0cb71253e2e3c9348d6126334b5c96293189edb2e1c74f8f6d1eee41626b0cb711ac1381e890904717362e748be8b8f0d9650f4703928e9a731bec9aa53dd831a4f727b6cb351eda416469c9182a5632cd481092b09b6f16f41288d83094e3b0c6fb5281a50236da708d121205b419c96b93b3207e41749f193db8ff239927cdc2591f354d8e79d9472a1b70c3413190daa2ff4eb48bf505ba0b64d8c9ed5243a4864ecc67e906b205a40f26e8c0771ba238446e94ec5902a389c7128ec4a51b2fcc6ef931524c64aac81f8bb11cca097c9f19407251a41729a8c159101e1f7c27a91ff1e9a34049a84fd79032063440784f50fbe4bb47eb86b121860c0ca0250f982ba057c99853838bd6192c7205273a7321ca49394d619ac234649c153eb88ea4fac87c52cb88f250b2816cb9b173a45f481f86cb1cca4d369a6902ca53f2cd494f531597e633f26b0cb71102a4aac6b09383966a4e0aa01c80f0aba500a666ce791d864e6297ec7d5240138ae7158f009d1f3a3c97e4ceb901e16f485a936b23fe4fc267eccfd232a40fc73293e320ba3cdc7358c0322dd39f63d7870d1e021ca473e4f098606386a913cc9f1a36489a958d14f1a724f8298ccda726314dde74f905a9ff7440c6bf84e90b2148e691c928e9bbb305c6ee5043a0ce32d48214cd9971e419c6ef8cd8a63341ac98c517fa5be4d6489092d71b4e40849478b8f25564b14835903f1cca4f8c957905ca02f098c80b5043a07e4b5c73293b3205b41749f15239a47240b45959042a08341048bf8f12a4af3e348a192569e6f307479b4ddd983a3772753cc1b1d4d417660d8f36a5bf2cac96f503f984640fa758ceb120b94f6e9ed905c9d233a4482e50599d6241627b6d3db20b1416e9ed905a9c0b38147b653e1a7c23fea773d3e116f94a9e9538b7ca7cf4f9ca054fb79d7a3eda8ecd1d91015348e69188189a43348440c4fab9f563b9a9a2c41f26894c7e2db931ea87350e44064ccb9996478a644cc8f19114cce9998818a15732348555115a89637c48344d65a0fa0e7c81d8d78a68b064c67f4f358cda448a766c1b307ea0e7c81d907d1c1d4c0e822907d26614f7e19a83291f7a4f7a706ce0d260544fe89f9302a25f44bc6e352bfa57e4cd46bf4f878a7e150c7c353fd9db64ff46bf528b83ce4a2a759d0971d653d0640986111e81398686e940699533e448f64f69a8fe3da42da8538995f32bc65453ef9b7a3af49f78d7aa3db0e5418091eca52b2e1c74f9120a25f44bc6fd4f318ec64cd287dc6df0dae38da7afc8170f5e33ea9e2cec327513a3e2688ec2a67b203c25285971fe9382e529922a9faf4a6c35486a71fad461e5c38e9f230d44be64f8d5c9ad31d746b45167a892459a7dbcd7b1de246428f2c7a123c93d4e9d99087248534169d68d04995332a48695375980a4eca6facd2f1f493eee5c78c95251d3c566098c151e2a4bd41b880f11f75402e147829520154f7604f93dc9f57204c1c981e7035e08dc7d54f39847a3ce27e8c22b044a03629fec55327f93eee07988229ab33d348cb53d39b7a4ce279cc03726054a7e94f8b7a9c5b1ec428892bea3f313ac8fc4eb79c6a))) (q (q (ReplayFast.packedGroup 6 0x5f4758851b0a321dec3c39025011e36f4a168e511e0e3e82758d2a725ce1fdc54b8a69101e39fc7698a19260a265c8e68f8d24ae390ca258a530fd61fb43d884f51c7a2c7c50c8f751bca1fdc54b8e01246e4c144cb8f8d16e22e1c4098f6b0fde1fe45f98bb121fa4e1481593bf1d62418489092d7262a4aac5c79363275a261c8f14e07902e30141818e6b14a636cc91d944b246e381c58f8a191bca380491b8bb11c5a3b74796906120ce40fc73293e320ba4ecc96b9121277e4e1478990fc9c0f281c70385150a321dec04793a121c24cbc81593bf1d624184833903f1cca4f8c82e93b325ae44845cd8b9d1dba4964365915119f23ef46648b349c0f281c58f8a97180a205c7358a531432379470092371032101c18187b110263dac70388171cd620641818c05163e16f48c093cb1b4a51fc7e78f2d20c2419c81f8e6527c641749d992d72242463c9df8ef520ee08a411a91dd1c2d381e4cb8f8d274a43f47d1902b277e3ac48309067207e39949f1905d27664b5c8908e071c7a4d7c8b98b349f43204c71a8f231f4211d49f44fdf9fbe3acc90f4e3da8fe38f476e52a7a5ce1fdc54b87ef0ff2204c4078e7f1762464c40b92a70a221e1c503902514a636f4a1d9194a54f39fc97387f90fee1fbc8c988171da61ec454b8813101e1ba45d89305254e464c40b8819102618643d09211234d4a9e5038a53232b3b4c4cb8f8d239a203c7ba8a69163e43f49c291951e764eb44c391e2a32b2fcc74f8b8710263dac58f8ed31432203c7ba8a691bca38044cb92571f1a390ca25923721fa4e14815905920c247348c988171806453c94a92d7262a4ecc9559195171e40fc9538e6527c641746098c150eda0dcc6ae89871b8d415e50c9037140e1444923ca190a7a261c760923c9ab34a0c6ac92449ecf3b4c40787df0f5e13a40be87ef10321fdc3fc83f5232609447b3811f02364144691830d035a47fca228dad0d62491a9a3c51b268d50d68b5943520ad3e8e54b938514a643f29d3c4f510261e8468493a6a67b203c3ef84f5094a4cf49768fa299233b4c80a82f5101e1f7c27a817d0fde20643fb87f907ea464c1288f67023e046c8288d2319220c340d691ff02d237dca22933d24ba4914a11847d24aa35fc29b938b1a5634bc7bf5165943240da707c81904a2464c769880f09d23634707916521860c3c186879122d23b5c7a69175199a14e480c807927323b2c0b4936ea2cb363440c8ed322f239d48ff815d203236b48b280791e9a45a40e1808f05ea41348678e389c1f383c7714cf99b522dc46fe88130c323dd43748bf3163e2ec450c93f919f24d642e985cd1d62415c6bd90611bb250ec87e8997270a4e948c191e71c0e4a3c9d692d7171e37ec84a93149ec350ec99c8ebca34f203c76984f502fa2064409861922f239d470791ff2032023c72885391a7e149c8d352e7901e204c73f86e9085218643fb87830fde1e3c3be87eb0fda1e2440c830902fa04841ca92e7072a05f43f7881906121e243f687eb0efa1e3c3fb88130852203c73f86e917e63b4c71690f71b863d8424e85970cf2023c81191ff02ba3d0499e87cd1e4247647ca8ec5212e04146f4918b19413d8658f8ed31432203c7ba8a691bca2a5c7008a531b6648eca259237170e38b44098f6b10322ec46e18edd1e3a205c6028e6b23262dc4796906120ce3d8409091ed03f207d40478f489ec32cd48c7912125ae4ecc7538f6127c63cbc60b916f25562e3c9479183270a3c4c87e52e7a5ce419433c808f0df64f448bb90231ca247fc8828d451fb612742cb933d0fae399a832d2e7166a2c7c54b8a071bfa3b4c409880f1e264194721944b273a28647ba8a691bca38047b59053024205f43748bf317622e1c52990fd270a460c8a78eb120c23d0c68a8d1909d24a948f7880f1da6023c7cb8e5123fe477c9ae8d4f21a61f5470451ef902e30148c9906716e24a3c5c7904725ae4ecc7538f6127c63cbc60b916f255651fc8f78dce9e87204c7b58395103218645f98bb11e86205c6028e6b2326419c5b8928f171e411c96b93b31d4e3d849f18f2f182e45bc9558edd24b2454476a4e67a3261abc7ca8e67212e197c32e8d771bd13d0e090817d1026186440786e91da613d4812808f228e34047cb91091ca23c8c8ff84791b9e165c69f90b30faa12846bd8f43020a3f8ca33803b0a9e3aa2973c12102fa20644078ed325ce04840be88191026186440786e91da6478497992dd1e4e023c1ca812102fa0c2440790231ca2057c0ae91df1f22434c64e838a9e4f3b4c0be812125e6203c40c88130c323c9c04791c09e4f04840be881910261ba47698f2721ce36747e98cf91afe484c6af8d6d0d0e3fac746815f19514b761ca812102fa206418488130dd23b4c40b8d5125ba47b4203836103f207d4912941b1e8e3d3494e8e152536386c29c8101288644ec9c6922ea383203c2cb91e1024205f48118e5123fe057c0ae8e891a7e3e4403c901923824492793d0970ba63c9c6bf92251e9a349a979c81906120fd48c98ea304a24bcc9719019280a489287bd19f23df3d348a34f1d901e165c090817d09ea409404791471f2e442472891ff08f23a2425092b8a5cf023c8118e5123fe4b9c0ae8ca91e394e9e40986190dd24e9c2e991ef1b5233e29d3cd7f274e43da67cc8131ad6) (ReplayFast.packedGroup 6 0x204c73f879b1ac6146c0908f012326205a6b1c7ef23261fbc3fb87ed0fd639fca0f93e11ac63d444098e7f0c32205c886880f09ea1fbca0f93e10b9e36f46c18f1e9ac7023c6dac81904a2203c0be8e511d5e47fc0af8db5101e205c27a870d0f5e204c3cd86192232358c7ff87571e2e439a78fc81904a205f439591191b6b406473a8df725f20c846da4f518fde464c3c4878f0fde3b4c407817d27c2023c7288f511ebe40647514dcda326205c38687af0fa239d48bc901923fe446493c872d1b99466e409860f102a176437487d1101e3e04873904f253a466c78f91db093a3c0c6a08ec320224a744078e89216613bc40b8da90622071c6684f51a7c247fc2d49022a5b7203c2de90f11e21507e9f087f70fde20640be92351da6507c29e87ef103214443f687eb1026186473f87a5101e13a499a93651f8e1dd440b92db1cfe507c4078f511da64cd43b887730a7a3f1c27488130a2205f43f788190fda1fac3fb86190f4a4f848e5919f283e39fc40787ef1ea2204c28888191aa23c2a8cfc7b1233e4ebc7388f4d1ca24bfc7258e3302520e249938e57035a057c97052db902a42fc3e886e9209e4b6c6d4939b06064f0c72b8d73264a39c43dc84071f65354629e8fc7266a1dd46a84f519da64cd427485110fda1fac40986190f021c8438f8e71264a1b9c7a88e81226e42fc2ae803b1ae24a1c8d68d311a6646daa0fc7ef1032204c30c8e7f0f4a4f84a0f8159256639ec3f787f727c21e9474593aea83f3b4c4098e7f283e186440793651e9e38b43d887ef0a221fb43f58eaaa29b3e348a64eab903209443d293af101e48441fa91931cea4b8c40b8eab203213d46bf91031fea3f947388d411a7a1d5c3ac8e831cb23b3c85d8fd4a83f39fc3f7870d102e204c407861926ca464c7a74e7b902a1f4437485d91f02484473d4e8b90320564205907b1d1609447758387012e05f475252b390261864861870d0e26205c9598f4f90261e9440a87d10dd217647a752a79b523e02973c17d0242408c7289104a6fb1ba49be514da65e408a9adca972896294c9ad522380823a5a9f0d2970fde2062913d14f244e4f8273fce7f0ff21fdc3f7881902b2102c9cc826504c6023c84253b190261ba430a85cd1f014f769ee808f031a48d49d88e33244602a48a64e7f9cfe2c7c5d88ed31432203c5348f751bca4b9c3fc87f70fde2a5c70087b1254e4514274941f1ee6415c7898d031c86397ca259385246e410c40992e71cfe507c769880f254e45143fb8a970fd63dd45348b1f143240547928997140e47344c3902b14a6371a815cbf3176239fc58f8ed31432203c7ba8a691bca4b9c3fb8a971c02204ca0f8f131a06390ca259237254e451427487b120ae397c9c2902b1ed640544cb87eb1e4a281c8e687ef011e261c8198f3b229e416c8308f730ff23b9c65a92d7262a4aac8448f6716e1410e40b8c052085507e9538d191a2a4a94769914525ce1ec458f8a19101e3dd45348de50fee2a5c70087ef0ff239fc5f98bb1170e507c5c392a71a3234549528ed3101e13a48a285951b1a4b9c3d88b1f14323dd45348de50fee2a5c70087ef10321fb43f587f9102639fc3748bf3176245945298ed314324a9c8a288131cfe4b9c3fc87ef0fd64fbc5038dfd1bb2464c6018e9f170e346468a92a50f623dac58f880f1eea29a46f287f7152e380430c8bf3176236cc91d944b246e43f49c2902b20b24184833903f1cca4f8c82e93b325ae44848a791831e762cd49d68e0f23ce146c9d2939f132d45965b88f25140e05f46fe8a531bb236cc72190fd28964e1491b93bf1d2241848b2851b0a2a14643c38da9204a023c6de942d21c23944a1d93611cee265c80c87d500f234d49d2947b23ce0bdc37c93ad1f524d8c2998b8f08fa411c8af80e107a632bca1b928ca2cb3dd450c91451bfa376487e9385170e13a43d88813163e2ec48b291e7275a4d8c5c7904725ae4c54955947f1ed21e5432f8d94a83f205c602919314a62dc46d9923b289648dca0f8b1f1da628647ba8de51c0248dc52984e9228a3454288853d2512491c29b8ec11e9a3c4c23e9401011e410c6df80e9286d507e5038dfd1bb243f49c293bf1d224184833903f1cca4f8c82e93b325ae411c5c79363275a40dc8f34d958ec63652792c80f09d21ec430c86e90a223a4c68493351e4a39c438b87690ec61ce423c8ecf257250b4a0f53ef901e13a43d888190c321ba428892111d26342499a8f251ce245e438b87690ec61ce423c8ecf23fe4fbca0fcda90dc634d46d652a79da628644078a6925ce1fdc54b87ef0fda1fac3fc8e7f254e023c7898d031c86512ca0f8817180a39ac40c8303163e3b4c50c8f751bca380491b88130cf23c4c7b986e917e62ec48c98a5316e243f49c293bf27824184833903f1cca4f8c82e93b325ae32d49b193ad27ea281c81b9043145628b464c94350a9e3fcc6c5849d1dde3f7a9fac8130c321ba49fa8a191f1e370c8f38fdb098e3bf2821ce6b17e6464c5298b7123ce4efc9d693c126c64184821541f8df619e43d888130c32203c37494130bde3514a0f8f231afe1dec2e98c911f294a9e4098f6b163e3b4c50c880f1eea29a46f292e70fee2a5c70087ef10321fb43f587f90c3239fc5f98bb1170e4a9c5b88e071da61ec43fc88130c32203c73f86e909ea)) (q (ReplayFast.packedGroup 6 0x39fc1c981e7288e0ecc21090e30a224c143f68233046a4f74645808f21f2393c94d927b20aa3d346c980ed1b9e0384736807925f937ce4078159200e4a6c93d83f1030e34b46f98f8305d23d6c7d39217006a409c67b8fab243603d491050c99b32206473f90c919c243246cc917899c305f401c8397024232c49368f9782420e5c01c817d05ae10840478f971b9605740af8e2319c145e676987b1103210841288e19101e39fc16b839323260fd473a9179223e205c971901902ba057c7a38e5b09ea388c856808f1cae0a4c9a9900924a5432640c84211cfe43249e4936702b2499404b9026a6cf432473f8393024200e49369367020620642108ed30f6205f49e48b71102a2cd45c38d99164250445d8880f283e41a48a38817180a39ac80b92491dda3d1c0af90771ca2322c7648d25230611f46528fbd1d2250640d78339224235f45f992d71b4e362c93193b31d4e39949f18ddd22de4aac5c7928f1a364c749fc51478f1e451a864d3a31029405e0f69016a74720649d18623101e14448a38817011e3b4c73f85110fd6206421087b1024200e40be90231ca247fc0ae815f1c46432423e8c8b22b606ac90350c9a19214d429f85250a4640342cb85991d9e431a8a3c80f024239fc01c817d0726366440c8421011e452c8a38f97032644240ae815f08fa3b247118c8b22b638540d5931727b20b7c9724de19bc220526ccc6191b3239fc1cb8121007249b40be8cb11e3a2064184881510320fd40d9936d05ae094473a904b1f9610149264d999e3a20546cc88190842102c128907b1dd5366678e88151b3220641fa8e7f03660c241c98e41024239fc01c817d0a22203c40a82d70842023c8a3914b1f2e44240c9815d02be11f4711915b1d92086412c8cf11b4139068c98816a40f481c40c4f1d9032108478e808f24c93c7673f8f1d011e39028f5c819084247ac09381291c2a506a78ecf1d0d0a1a0436d880f103239fc769808f270e49c43c490fe9e3b203c40c83090dd2108473f8ed31e3a11ec2de87eb0fda1ec48d492990f1e3c6c77d92d51dfe3c4472b8631102e3a846c5849d28b6361c94d8f47080e322c6dc803d1ddd3c763c48f1d25ce203c8c993d0a5cf1e244078f1d27a2023c40c83090dd2108473f817d007204849739147229638fc24e86bb1fb6064c7ef80ef06ba0d7c7c18fbe9e3b1e243c78ed30f62023c40788190612108473f8f1d07ea09448c98e7525c6205c80c913128723d7c72b8e2d1b563d34a3a90a9278e38ea78ec08f10320c2473f839308423c7440b840725a23b4c4078e2d1e3a205c7358c0516e22e1c59a8f6b152e265c7c691431bfe414c0478a69103210847ba914d1432495c721944b1a4a3a4452987890efa1e3c8e68bb121ee3b7489092d71b4e419c4c391e3275a4a7c5c792ab258a3a9c73293e31bba45bc5f987d10bb2424c27393c31caa1cda968d3c926ce05f401c8121228e452c811810321a6064c0af8e231d923ef484b81ab041606bc104833906660cac9ca8d7922b64b4470e926b27aa03547e480bb1c8a329c65e8e4c9e3b023c40c84210f121df43c78e7f1e3a50e64078309072610849e480390242451c811910902be11f47118ec92872456a78eced3101e38b427a86e902fa048487b8f1d1ca23adc2938dcea837206486d83090842101c8f581292835390640c90db1e654e1e3428681101e0c241c9842127924d9c0be80390242408c3d88e5102be388c7648fbd03560ccc7a3915b270e360423e8e41102d50e60d58fbc9e6741f47994f959032101c86e8f09280e098c7a350e79026439c7ca4c9796e24efc8c18b71102a44848238c971db93d067a090f70a3e50e28cdc8130c32108440788151da61e6c827929d23354b9e21091ed25ce4c22862ca191f1e431491e91e6a8e351c47df51ed884247b47149022a16b203c2de93050f62186485a8701242a500c7885009901e40249259244a83f3b4c50c935a9cff39fca0f8d63254e4f846b187ef1032102c128815927314a9e3f7881902b21fdc9f092a70fde20642058813102a1ba43cd86190bb236743fb93e124ca025404b8eeb24263852953cd69102e3df49538095203d4a9e40c815902fa3a94906811f0606385a6b4c813102a176437487d10f3618648868d690a2a14649534eeb9032056493280971dd5358e3f788190fee204c73f879b0c32203ca0f817d27c23b4c6b192251cfe1fbc409879b23be146c0908f012326205a8efc7ef23be1fbc8c98e7f10261c346b1880f1f8e152c3d7941f09d2346468a87ed0fd61fbc3cd861902fa4f8493c87d51f521b9c9cd8d191a2a1c343d792790f36173c9d590191d454eae7808dbd1b063c7a9cdcd9d21a5477e8c98816a44b20548278d69253a046c08f93df9c2a4f7a94ec819102a35a440b879b0dd218642ec8d9d217e13a49b290d325f2152c94e8263244a3d343d891df0a661464323939a9ad31c346b44d63901e39fc9b287ef10261e6c30c941f27c2358c40a90bf0fa21ba42ec8f81253a1a046d48dbd1b024eac0908f0127bd4eae6b1881510261ba430c8e7f0f36203c2ec93650fa23e046d4941f2756347c85f86811b7a4a746ce87ef02fa4f846d192f9102d4f7e40c8817080e0c0ca0393992836057c0e393dea5f32064203940725f20cdc09b4da39da6368c8884d638fde) (ReplayFast.packedGroup 6 0x1bec6cc87b10c462cd40be923514d2281c9d2808f239a3dd499e908d08ea261c66593ad253e32d496b931525564224a059145222e4862816cc05205a4a7c9d689871c054c0640c817d246a023c73f839f279200e4769881726021ebc27a87df267a4d1c69c907d05ea436c87c8e15266235648b493991e9a4bb46808295050e14e48cb86b127f63dc46678fb5026a03a4a124d39902e1f7c9808d39211a4f442f78ebd285a11d42548e952615379e9f08ed3132e3e3473f8819252e294c54b93c91bce3dd40be923514d23e8c6cc8a07239a44549d689871c0544565f98bb1170e2dc44cb8f8d1432495c915881926064454a258d251d22418459a8f75102a4a7c5c7926925ae4c544c392a89bcf4f84769881709ea36643d78c03170e286494b8a07132e4e9492b8f8d011e473473f93c917e605f47ba8b71102a2a5c40c8bb1246a379c534923b1f46512c97d8a5322fa3ddc83e82f521b643e4998916921c201cc7a68d01232e03840748f29286e261c7968ccb20c24eb496f9359205a326491c4cdd9c2a06bc0df8cdd1eca0a841eb8ce8a2fb2e1c5f98b71102a2ec46928e9120c245f46e98c999806205c5c38bf31762326464d916b1e525064708517d9806205c5f98bb1171e49a496b917d262940b65d893c1196a40b2684d43b0b7a1fac28887af09ea34247b093390fda388495c8ec125d6404c6d491911f0e3e24881849d26d6128c7f087d523454a5e9f092971032023c6ea52b98f5e1444a1d933925714a5e40c92971cfe442c6478e7f1032442c86d8ed31c5a1fb404788150fd6144440b87af09ea1f7c738907d267a4ed47ac90f919123d346808e471d764af47eb8d7f1fd21b9475f4c8f90320c0c86d907d276a43e46478e16a72313d43d785111f1a265c7b08ec10a524e428bed3b3255641ac5cd8b9d22fa40fc365934d27b538b69f088191c5a442c8228e7f21b64ed6047907d276938b66cc8ed31c5a442c17a808f239a39fc7bb85111eea205454b8819102e300c27a9305132e3e346f38faf1e524a4c5348f31270a294c87e4f3194321444982899724ae205427a87b10fd61fb479886231e1e2fcc5c38f7516e22ec4534923b28964bec796906120ce40fc73293e320ba4ecc96b912126b24b7c9d68a53130e478a949ced30f6238b431182f5011e14440ac818d081601dc91a92931cd237447e892a326e6344405580ad232e088c117853d21823f042be85831dbe1e84374900d1b36148475b4faf806a08f402080e91f5e3a5c672510ba7c2442a9aac6790df6342438b873d0e824d54a098d7b266a12a4894510ba216023c6ea8818a2174f84885502da0c240b2885ced314d23dd4885881528223dcc5b88a971da628647ba8a691bca14447898d032476512c6e29069166a480c9e087b12286205c60291cd1b4e2c849e68997193e294c81093ad130e478a6d3d143102e2054a088f7316e22a5c7698a191eea29a46f28f131a0648eca258dc520d22cd490193c1180a460c64fc8150cf23dcc6cc8ed30f6238b43118511152e2ec47358c9f196a4b5c6d39067207e39949f1905d27662fcc77087230e4a4cd47128fdd0932127477992bf0bc651e264fca530f6220542888b711432327c4c3923d0b7a3434a1d91a9279617a429391d0a8233b4c5348f7522162e1c54b8ed314323dd45348de51b323c4c681923b289637148349143180a205c3d88e2d0c462cd45b888151762480ca088e9116423dac7498a531f1e2fcc9b290bf0e221c8c6bd9335130e3b74862917e9f1f41845c38ed30f6238b459a85111f1e3dd440a8e6b20ce294c81f8e6527c641749d992d722423eec76e902109d2491ca365411a82241a48a18817170e30145348b3516e2480c7488bb11da636647168b3523063eec96b8da7170e1ec431185111f1e3dd440a8a971cfe28647358d6114a64eb48f39067207e39949f1905d27662fcc77093650e22261c91e85bd2876474429393caa2173c4c54b938514a643f27ddcb8716e2205489090471f7650da8a1d3e1152e366476986230fda023c8e68e2d102a1fac40c91430df64d5433c941322164d0c74290ed1eb2323497851438a224c144cb91431f1a37fc50c92572476512c83487b109ea188c7878bf30fda29a459a88150fd63dd45b88bb1170e3cc45298f2d21fa41849c2920322424b5c98a92ab171e4a7c9d6898723c53d667ac93789b3320641848e7f103236648f59179024205f4658839700723e5c9365179a3d636648bc51eba3d6203c73f93a32192366440c81590842401c1c981e721b64a6c70c826505160a0c1f8922d21c6511c93d83b3030e34b47c192051f923e9c05580a51d5d47ae86493a31cfe47ac3c493d0a747206421093a3101e056470c826304ca48b40c6927aa747206440a93a3219219e42108ed3011e408c0af8e7f02420e5c0ae8ec92702388c3d8803924da3f8c0be8e511962499437d914703560ccc1958339102e456c805840708fa32946dc91bb1c8a14cc2f1938ca7474e8c40a4fb788fa11ec07692e8a687342428884f50fbe3d34976934309523eda978c7df23fe3d1c7fa8d8725e1432686488191e6604846f94f339cfe436c9e48eed1e653cc67988e3c9be739fc40c8421219237cc94588169be739fc86481e71b322064210839321c6511c1d98df30fd620648648ed323c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c9d9906b207e4f6c9f1905d1e6e304c60a8ced25ea45bc3b58c9519ce4a3c8c18b2123ca1fac39d92fea7234f849c888191cfe0e7c95783f5036640ec01c817d05ae023c6e592351d9a41f495b9281102e13d4691815f1e8e39247ce8f3d1e724cea91ad2af02fa20649f092352722464c69c5391903239fc1cf92af07ea06cc81d8ed32326205c9c893e10fd61fb445d930124de3bb478d526f9cfe20646cc92af24de3b4c50c8bb1152e3dd41cf83f5036640ec9f0930114d24e445038dfd132e3e346ff918920ee4bec9b44eeda0be3bb41cf803902fa0b5c65d8e1320fe3924948916d1c194076047881904a2056480e818d20360c349bc5391a55e464c40b88191cfe0e7c1fa81b320763dd46cc8a9717623b4c50c93911a064bdc9f093011c1629a4684944b1b8a294c87e926f21f241a49c29368a1f341f487c526f811e4f849378f9aa6d30b5c01c817d011e372c8e689972326300c40c83f503662fcc4c393691c2648f497a8a5319964eb496f8f6d20c2419c81f93db27c641749d992d7252a4ac46b2d05f1ac94c0640c840b02b24e641318eed26014abe0be92af1032203c0ac93e124114abe9f0881902fa48d440a92af0cf21fb46f393650fa21fac45d87b10df64a5c683855d0952126487990b70d9e3ba471386a50d6a1a8c23a8ff51e6a196294bd29702fa39fc01c8de7102a1f44957808f1a1e4b3c84693650f62436c40a92af1bce4d9494b8e7f28f2395c8134d0f902a19e43158d0f0ba21a8c75a508da7c2379c95784f50fbe023c40c817d246a4cf48468815255e379c6cc881902fa023c3ef84f525824d1c78087af0cf21f4473f8039191e47c2846c70d0f5e42348d58475216147c68f891190e4e3ad2957d3e1255d409e40b93c9204e4f7aa2ec51b28ba36f286dc817039a20649ef90db26014abe76988151bce4abc8578817287650bc9b287d11032360404784071da611ec38087b1102a50ec2de817d1cfe41f417a9045214e4ed46c38c9304c6078c8de91c323a24c1c6de8f6324c2425c06184e9279601e47aa8d2b09a64e5c3628d469b03206494b817d246a3b4c40a8de7255e42bc73f93652352395c9efc819102e101c0be93c906064f7c6c08deb065a0ce493e8fb2a15f42bc9e952af94a64f849578cef1da639fc94b93c910324c0c3d88623080e0c0c6f3808f26ca20543e8803902fa409c70b91ff27be36046f5811f02060cb419c8e5125f249f47d98fb11cae070414682891b4a04149f58e1f1c3a3fe497487eb0fda3a148a053dfa7be2062677d3e11b323b4c73f92972792206498187ed1bce2054857870d09ea1ec42038303073e023c9b287d1007205f470b91ff0fd633bc40a870d0fd61fb473f93c90fa200e40be88190d0a126470a88150fa2126485b86851da61fb427a87b11cfe0e7c0be8deb023e041472893411ff23e4c2cb85930b32350ca1386e52451385670a92f90a3641cc9278e2b0e6a1b94a354cefa59e36f46c0847919de493c7a38e150a6e1ccc0d590ab038e501c8088337026a152c76c8eb5272e1b4c24e8e3128294abe54b8ed31432265c92b8f8d2456512c6f88f7510324abc0be815927c24822957ca6921fa4abc7698997239a261c8f152afa70a4eb497d93e11bce366440b870d09ea4abc73f92972792023c5c388191762358486d907d21f249cc7a44d61902e1ebc6018b71102a34948578e911ac22c8479590bf1b79379e9f08ed3102a379c81692971cfe4f247c5881702fa00e433c8c8f1a6d40b673f8819252e4f2481688171a1a41dc18193e11c2f385c7be811f249140b694b902d1bce3b4c40a943b1cfe4f24778881921b63a3c83e82f51af244740398cdd247d34365298d0d102e4a5c73f93c920924f8481350499da628648248db31a1a205c7358c05170e2054816914522d63b7473f929727922fcc5b88d99152e20645d8923b2896371497d8f2d20c2419c81f93db27c641749d992d722424c0c69250279032056418190271efa025c9804d0d902a4a5c73f8de7205a28ac769914527922064a1d8ef121b63bb476984f50f5e50ec2de817d0c464c14686851b0a3236f43c38da927c23a94757919123fe4ff2816d3e1102a4a5c73f93c91bce40b47c588171da605f401c8679191e34de25586fd0b7a46a43d88d0d08f6023c2f48d3723864264a384f8b903239fc7c5901521b63bb49f09300a05b3b4c50c9297140e40b45298dfd1bb22a5c81b9400a05b4f845c38ed3252e281c40a8de7287639fc9e48bf302fa3dd46cc8819205a39ac5299303143237f46ec8d03152e37c4915944b25f616f45b888151762349477886230f6211ec7488c0520c2419c81f93db27c641749d992d72242411c5cd8b9d171e1b2c94f91e926e24eb46c3851b1dda3a945348d16a05b20546f3943b1da64a5c73f93c9102e3a3c778530190320564205908504ca4e62747ced30f5e16f440c808f20fa43e470a90e11d1e4e62778d3050e023bc29bed37d1029379e94b8a071eea2a5c5298de7270a261c9dc4de7a7c23b4c50c899724ae3e3454b8e7f10324a5c5298df12456512c97d88151bce3dcc6cc8a07239a2fcc0be8f7516e248d453493011cd6323c692902d17e62ec440a8de71ee62dc47698a19132e495c7c68a971cfe206494b8a531be248aca2592fb2602323c69293c120c2) (ReplayFast.packedGroup 6 0x2fcc94787ef22ee2e1c5c7926920c647fc68c8d130b2e3b746ef9315207a421c90593ad2166203c8d484a321e2395c7618f21196a4042859c9972166362c6898d19102a407440994732732294c0af815d23fe4abc04c86230fde3364534880f1da62864203940721ba354c65a8a0720224e940e09080a167205c27a90b31a7e01e480c8f21196a0a7a9ecd2af1da6336440780990c4640744098d871cea0bbc3f793d9102a1ba4a39939902be05748ff87b102fa04848d0909d072a511c8a5819326360e94679881709ea4c14888913d1b9e11f48dc92831e8e330c7a2880f0b2e127469f8f2123093d167a281211b1a43dc9b74f45a74e35fc7a2803b28f945de40a880f22ee441469c8e6126f944ae73a8815203a204c3748d87255e3b4c3d890bf0bb21f448958ed30c46361c73a8815203a204c37485d90fa251cc9cc90e921f647fc3f78cd9101e05f40908f41233544ae89586d70dba455c96350fb902a1ba48828de09ceb361c9cc91ff203a204c3f78cd9101e4abc8ea8e75102e406427a90d91a7e43ea6c3cd87255e336440785bd05de51cc9cc815d1e9a45a404c91ff203a204c3f7933323923354a228f4d255e026480e881323421fbc3d88f2b23aa205aa22cf9f23aa39d41fa881720321014a22941d101e0a1c69c8fcca83b507403c8dad1fea165c87d541d85de50746cf8fb72439361e59a901d163e4e64a398ed319b2203c2de89971f1a4cbc8c188131ed62dc49478a191eea29a46f28a971c02414c5298db3269e512c9ce914f102a416c7a692af01320bbc92291cd02ba45a46c3817d1ca2047c8d085b50b7e188c3f7936517e63dcc5c38b8f24d2418ca1592af0dae1b7495780990c463b4c3d88cd9101e227c87a901d10264e648ff94731e9a46842de88150dd205f4728811f0fde16fc2da815d22d2361c17793651f2a071c54b8a53132e47349228b1f166a29a47ba8a191b664d3ca25939d1ed63e349979183229e3794700905320b62dc49478bf31ee6101c8088cb502be48c403c8e6b170e2e3c934906319a63a648818ff51df21d0485e932923fa35d472c4ef98b7e3014833903f1cca4f8c82e93b31bbe3be4a0b8f3f1c3a1f9c74b8f0d08fa376c326542b902e300c921908724164eb44c391e2996b1b748074f7396e220544098f6b163e203c7ba8a690f622cd450c91771ee634e433c8cb51f2a39aca159063287a261c8f193ad241642246ef8cfd24c640f481f90391cca281c9f18e9320ba4d549ba5365902a204c3d893650f363cac85f85d9209e1b5c3f586dd102e35ec9ca8e59080e394c3648fb89f6f0dac70e53999da6286466c880f1eea29a46f28a97203a2c7c7008b3510263dac82992af0132188c3f7947302fa4c7c81194551f324e6408f90191d86101c2028079102e300c27a910d05de4c14888913d17e6265c23e8fb71f3e348c0c48f8d24ae4ba4756881516e24d3c0748a53289650dc87e918f270a4f048c1928f196a418c833903f1cca4f8c82e93b31bbe2e3c69c8b86a03b4abc3f78cd9101e51cc769901d263e44c44078ed30f624abc04c931f241a37b48028817203213d4177911126ae11e46c18ebd1fce41bc67d5131a186203c3d883032752205c80c9131222233ec2f592caa03b4abca39815d02be483c8654cd9a8e64abc04c8dd4a8e71fbc40c4ed182063b4279dcf3b28e644848318cd89aa7097c177935710261ba46a95159902a1f242af8597201e45648d98ff4a72347fc2d39454a2c311f423d9160a6df4dbc6be52af8fde1fdc9579391203a203a9c8ced327224d9495788191cfe41b401c817d011e49fc709909126f238ec07780c30196361c6468c930a36470c83a506da0da4abc9c89193239d41b69f0906d1cfe4abc4cb91cd1bf22a5c4c38a071da628648208e0528963dd452993b9270a4bec16b817d011e36449c8908f24be00e48488e13206e20646ea8a6919964eb496f8f6d23262a5c8e6906d140e3b4c50c90411c0a512c7ba8a53206e20640478dd514d2332c9d692df27224abc6cc8bb1102e300c3d784f5267e023c0be92af103239fc28d90e11ca238ec0ae80c701824ac483e93b51ec60f6466f533fa67e2c8479d9227252a4c6467390a31cfa3b9c59a85e5225d4ac6769881709ea36643d78c031cfe41b401c817d27224abc5d892b1236a4a5498c8ce728ae434c94f83211f262dcc8818dcca0db4abc6cc939120da464c40b53919cfe4abc40c939120f243441cf803902fa4f241fa81b305ae094482f8ff125223924869919d227d434676990d1255e464c72d8816a0f3434495792999da6188c94c847b0f6241e42de9193102e13d477885330aba129c697901d281143468689391255e39fc16b881904a2464c7e582871cea430c9e850d19da628644cb92571f1a4e445b992af10320fd45f98f751cfe0b5c6cc8a9717622e1c1288e9f1ce643445298ff1247e37c4915944b1aca4abc9c88b731da628644cb92571f1a2a5c73f8a531be248aca2582d7103209447398d991eea3fc48c9881709ea1ebc2888e711a493596503901d1aca4e945348b3520d250048f392031e5a4eb494a9061253e4b5c67393e1262934968c98c03102e3a7c5c38bf3152e20645d8901d14d243f49c292fb1e5a41846b287ed1a4935961fa81b31ac9349631185110f5e2ec459a8d25252a)) (q (ReplayFast.packedGroup 6 0x490440a86790606097ca2f938f02be47fc67a88130c3205f47a68e510b6a227c9bc811f234a425c9ca86b90d4a1a9c7fe85950fde439c7ca87950f3e3d5a906d20d2602203c6ea92af013205f47cc8f4d1da643847ec947319ea204c78488170f5e4fc488884f50a724ea43258d4ca7533f649579301101e483440a8ed328e633d4409825f013243840be8f991e9a375478488170fde4ea420283ff27e213d490080790f5e14e4888847d227a3e7c1769455223a3f147b092af013205f47cc8f4d1da64384980880f28e63f6467a88130c32408c6ea920d1e12205c89e88151dba2e1c5b88b1f152e28647ba8a691bca3804a2a901d2476512c91b8f2d27e213d4900807914a644743f793a9080a444423e910d17e6300c7cf82ed239a33ac4cb80e11f1a3c5487e8987270a478c9df93ad1e753d8689393a71afe3dc47b08d8f01c238748fd80a702060e6409a5455a55e4c044078ed328e63f6467a8813013243840be8f991e9a37549068f09102e4fc427a920100f220543f7913d0dd2515408f82ed210a3e740e18fad2536413484b90dd23b635fc36e8cd29e132054407825f05da0734181840719723c248e282991bda4a848078cd300f239746bf8d891dde36e43df9200a41b4abc04c9455023e48347ec947328524142980d2af013248343f793009bab3b4c95780991fb243849069455023e05f47cc8f4d1baa4c7c40a880f28e633d4409825f0cf21ba499e92af1fb20c0c3f78deca67b205c3d787ef267a36ec89e84f50a72449c9e292d30d4e1ac486e8d4d1a754c7e407931f1c5e157c7314dd5a55e02646ea8fd8a4872e3c92152b5901e1f7c9578fd928e6440495a86e90cf247fc04c8ed3272a1ad435c86b726a237846c692ad1b5937863f6861921ce37843ca879f227a16d4412531f901e4c7c69093b7102e430c3d7933d286140765298db2a367205437487c9101e45648d98cd31afd51ce3fb9473255e097ca3992af01323b4c80e90e102be3364407817d0a3639449c885110f6241dc68c8d1d1b1a16542748e6f1a9e39e480c807922c2352c299941521a600b47a3945d1f3a3c64a205077966a51cc95780991da64074870851120ee483c58f918310263dac8ea8b71251e2a5c50c8cd9101e3dd45348de50a364d6c6e29069261a453c40a905b1e3e2fcc311817d1ca24e4428a85190fde1ec48bb8da90dd22e1c64b8b8f20c60bbc68993a509ea1fb48aa8e371f4236f436c86f90efe1e543cf8dc9224601e47ff9019053e0a6472b91d31dba4a946bf928d21ba334a9d2ced302fa51cc66c87ef203a146c9579391101e0264728920f10263c7c8ea88150a3214546d486e914324d6c58f90e10a2241dc59a862322ee2e1c64b91831ed62dc49478b8f152e3dd45348de51b8a41a4986914f20b62fcc8318d13140e38ec17793a50f6242d48d480d321ae4b6a9d2c997274a06240c98a5302be057440b8c051cd60c0c9f69067213a44e481f916b1cca479c9f193ad20ba482c7a9509d813242741ca931b074a511a689c511101e344c6c58597093a3b746ef93b322aa3c1c6de53b397e6205c6028e6b0606501c9d9906721ba516c7538ff9212e399408293e319560e5482e51d599b2203c7698f1f0fde475440b84f528e60fd459a92af01324074870851120ee483c58f91831432146c9ad930d10263dac8a78a971eea29a46f28dc520d24ddc1658bf30c46294c0af815d02fa394471d8a072722145428c87b1253235143f68997252a42949d29063213a3a7c6d486e922aa36f47838e371f421b6437c8ed70f2a1e7c6e4912300f23ffc80c937f1bee00b48ce4e9f970e3a7c16588131ed62dcc739909f251e48fc5c7918723ce341498a4f079e0e203a78fcf1f102a1f4490788130f36188c769901d0a2a146428d85110fde3364407817d217e36a48278dbd253a4ec278fd2af241e0264a39901d21c2057c28d85110fde336440791d5102e13d43f68f1f0fd636d29bfc2cb01320bbc852937f1b0a0a649888cd71e8d4dfe8d48e5726fd35164078d450df6165c877908b0d5e14bc326520fa55e0264a39901d21c2057c0ae920f21954076a3992af04be336440794731da605f495780990c464074409939923fe05740af934f21860c0c1ec881727a213d4177930522d23d340b491091b9e11f49418f9d264248440168ed721a646747b8915f0b2e50ca8b4c30d22d14d3e80e8a9719b229a44078f751da62864a39939914a636cc9a7944b1cea2dc48c788151b0e2c7c59a939d1bca38044098f6b20a6188c3f787b11e264cbc8c1905b251e44ac5f99177170e2e3c9349063239a4f648599371132e355476992af152e3364534880f1eea1fbc04c8623203a51cc9cc8a531b0e39d440a8b7122562fcc4099177170e3dac59a8b1f1e264cbc8c1928f171e28646d9934f2896463c9348de51c02414c9ce905b20c64f643d890b326e2265c88d82ef0dd247fc2038eff2271355640b8c032486421c90593ad130e478a88dc7b10dae446a77fcd8d1dfe355423e807922bd44e65c38b71102a3b7489c8ddf140e4c549d2903d210e482c9d6898722594dc623d9370a1674f649578ed319b2203c311901d1026361c73a82ef102a28647ba8a691bca2a5c58f8e01166a3dac82994732732294c6d9934f28964e745b8918f1e264cbc8c1905b2256) (ReplayFast.packedGroup 5 0x1b744099395102a22543e7880f10264abc17680991ffa0a1486794489ffb0a8403c8ffd2206159c8d8932b261d3dd695794731fb24834880924116e233d458f8a971da628640ac880f1eea29a46f28e0114a636cc91d944b246e057c04c8f4d26f20c3412f925b102a204c2de91ed02fa394428d8fad212e4ad45c389971f1a4cbc9df8e9123420bb4922923f239a16fca038c0328be4e3c30c86dd1ad22fcc84b88150fde13d43d78b711eea2c7c50c91571f024e9c4c38b9b140e40c46e3912126c6421c8319242a80f3f649068159101e4abca3991012482205404c91ed0fde3b4c27a825f28be4e3c0af815d23fe33d440982ed039a101ca0390dd29063f649068159101e4abca399101248202648f687ef04be501c86e84070606517c9c7815f19ea204c30c82ed02fa3b4c7a68e510b7a16fc8739379248a146c8e2925b234a425c6c6880f09ea1ebc36e8f80a90744148e2829900f2520c73b92010e8e342c36e9267227a36f424c945b212e513c9665105902a056440791ff0cf21f7c928910522263a6a6c6cd8d1c3a488c6be4f81902a204c9338f81272a34a43ca879f1db214da8f6d2af013251cc7ec825f241a4404920881519ea204c176817d102e47b40e68303080e4c0465c91c5053201e467f8e791f3e144428d85190a2a36a43f7940721ba499c6c48eef1eba45c467190831afa0cbc6624f9fa41a3f647698817080e4abc12f9473039a33fc18180992202517c1648f9f268a48347ec8ed3102e101c957825f28e60bb40e69301053201e467f8e79238a32e418180992202517c9c79241102a056440791ff19ea204c30c817d289a4564a0390dd1db635fc2e986c5272e391c0618fc31c6a4e229a2d44f268a3d1c3f7940727da3d5c8cc847d07523dec0c494209db720544078edb231a476c6d290971f7a3bd28acc815101e1a0c3e491592366334c7fd544d9b1211c477787b1289933fe95788171fb2097c2039473260247141768cb90606073404c920d2202517c164938f248220540ac880f02be3e7c0be8ed31e9a39442de889f26f233fc28d811f24b6469484b87ef280e4fb47ca9199064a476c3dc83a91ef645c48fd942108fa010429b8d7d1ee2331a980cfd9102e0c0c957809928e6097c906910128be0b247cf817d0fde4fb4980851b1c76452c8a98dd4a60351cc7ec92af19ea204c90691012482026412f945f271e3b4c40b90e7220a205433c87ef280e437474d815f02ba1864a2792cd26023d5a6eacf7b1eb94c0684b8d289eaf205c2038303039a0564407815f02ba3d1c9669199064a1ee4a2650e7a8e63f649578099241a056440787ed2202))) (q (q (ReplayFast.packedGroup 4 0x425c9008d3f272a01e46bf86c52099457695786dd1e9a3f649068159101e47b427a92af013251cc12f910128be4e3c920881523fe33d4409861905da4574845851b0a32145477288151026359c89d84990ef23b1a772cd79272a3b946858ed32116146c2888f4d1fb248340ac880f23da13d43d792af013251cc12f910128be4e3c920881519ea204c30c817d1dca34a424c853328ba154c8b14d0b893235fc6de945d1d7a436468591d72032459a6bcd2af28e63f64906815f1af2513c7ce4d79a55e51cc7ec920d02be057484b8fad289e35e2845cfd9241a05644078ed323da13d47a692af013251cc12f910128be4e3c92091ff22ba0bb467a881324a2501c3f787af02be0574888913d08fa47747a38f9d03863eb484b9395211635fc9338eb91ade0a8c80c8feca117333486c807920323d8a928c159101e13d440a91ff0cf21f7c928908b220a444c44a90e49e9b3f649068159101e51cc957910102be097c17680991e9a16f49bc9245061a496c6c692af28e63f649069101248233d47698159101e057c04c8f4d26f20c3412f925b102a204c2de91ed02fa394428d8fad212e4ad417692450fde070c2da85bf09ea1ebca2f938f23fe18647ba90dd0f9e1f3479090031ffa425c4098d8922a234a46e08d7d1dae14dc9c48ed09ffb) (ReplayFast.packedGroup 3 0x3b4c95780991fb251cc1768cf510264834880924104be517c9c791ed1e9a49440ac87ef0f5e057c0ae91ff0c3205f466690d900f240647908f63242200b408f91b921a611f48fc50dda1ba1a14340868f0fda36f4983847d23ba3e747908d3f1ffe449ca348ebd1a3e3e9286ed15d21ba3d34a038fd9241a056440792af28e64404920809923da1fbc76984f50f5e097ca2f938f19ea204c30c91111af24e546a48d6b0ef24ffc6bf8d290a6634ac6fa5111a2ba3b4c95780991fb251cc1768cf510264834880924104be517c9c791ed1e9a49440ac880f09ea20540af91ff222244f423e91dd1e8e3e740e18fad1e42)) (q (ReplayFast.packedGroup 1 0x1fdc40853e1a7c21fdc7ec9473255e02647698cf504be204c90691ff02b2057c880880f2482517c40a938f23da1ebc27a94071e9a45743e790dd22ba) (ReplayFast.packedGroup 0 0x406880b27c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000080001000000000000020008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000080001000000000000020008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000080001000000000000020008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 101, 156, 175, 207, 219, 235, 251] 0x800080008008000000080001000000000000020008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
