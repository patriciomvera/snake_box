import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15aeae292)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x185703604)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10aa13) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21742d84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b23544c859)) (.fork (leaf 0x12223c46889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1181ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bf)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x152874)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc217c2d857) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc5388f) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15eeb656a)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3646b857)) (.fork (leaf 0x13a2444688b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x117197) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ba1742d81d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x10e1a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1686c9590)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43284d) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744c821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea19431825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2744d81b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x154878)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15deb4294)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842c851) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x1da2b45282d) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459833)) (.fork (leaf 0x1b617c2d853) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x153876)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc296)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19a2744688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x176ee62a2)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3d86f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844e821) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c4568a5) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15587a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3446684d)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14a8e4)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1568fc)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e859) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e234467851)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5)) (.fork (leaf 0x1da2c45682d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2298)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca35462845)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a869) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744681d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45782f) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x160eba296)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ae34c63857)) (.fork (leaf 0x19a2444688b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1aa334628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b3)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1171a5) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f42e83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10d1c7)) (.fork (leaf 0xda1942682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1b434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xd219c32829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0x14624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e6b5568)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c63857)) (.fork (leaf 0x15623c45883) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122814))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233448851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14d86a)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b617c2d84b) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1822844e899) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x116a2b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17def42a6)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2d857) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61ec39853) (leaf 0x124818))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1161a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043c861) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21642a849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee35c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1776e72a2)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0x11a804))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1b616c2581b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x184f022aa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15b6af292)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15687c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742d81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b44682d) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1646c1298)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x63e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22844c889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43b859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762bc5582b) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1528f4)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13a2644a893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5382f) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(finish h)⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14b8e6)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2444688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1736df2a0)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c43786d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e638c59873)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1422744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1021f43683d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf616c2984b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43282d) (leaf 0x120890))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xca18c22825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1762744d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1548f8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32849) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1aa34c62895)) (.fork (leaf 0x18622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5294)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c631461883)) (.fork (leaf 0x1d61bc35863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be36c6989b)) (.fork (leaf 0x16224446889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf617c2d84b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1538f6)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x10d1a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11b806))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043e841) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21642b819) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be35c4b857)) (.fork (leaf 0x13a2344580d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644a889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xee19c2b837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x176ee65ca)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c434831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c31847) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x72064)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14e29451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b45282d) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346288d)) (.fork (leaf 0xf21d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15d6b3294)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e851) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1101f7)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x85)) (.fork (leaf 0x1da2b45288d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e43a859) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17aeee2a4)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2b81f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x103145) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1616bb296)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b5)) (leaf 0x1822e45a839)) (.fork (leaf 0x1c619c32863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x151872)) (leaf 0x1722dc53837)) (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ba2744d895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x6604c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1151c7)) (.fork (leaf 0x1da1b43284d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e639c728e3)) (.fork (leaf 0x1762744d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d439865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235462895)) (.fork (leaf 0x18624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb6294)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b819) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3646b897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c32863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1e638c698b3)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5602c)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1c22844e899) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e636c69853)) (.fork (leaf 0x12622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee35c63857)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be36c6785f)) (.fork (leaf 0x1b22644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1762bc5588b) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1776e75cc)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ca31452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a824))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1b432825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c45682d) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1857032aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3746688d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x118a2f)) (.fork (leaf 0xf21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb22f5cbdb0986132c05e84f30601174619285d08a8f15142a387f08bcf056c2ef45e584f230ec13945df8816101c18045dd919223445f445db97aa170410a81ab04dd176624885728ba728a42e945d594de299c5f445d3945a0c0a2e8c31f05d917360928127060117261d683ab05d916b65e98235185608c22d4c17310d602842cf822a857f2f644fd82bf13fd169e1ce839905d916961b783750601168e1838bcd010e022c180803100c204822c8d09321450fd61fa8efa8b170fd477c458987ea3bda2c2c3f51de915761fa8ef286d70dac704455b86d6381a2acc36b1c09155e1b58e028aab0dac700437d86fa37ea2a9c37d1bf114ae1be8df68a2f0df46fa451586fa37ca1c0c3811bb9143e1c08dda8a070e046ec45018702375a276c3811ba913760848dcc89b30eec6bb44c1877635d2259c3bb1ae512c61dd8d70894b06e46aa448b876a3512244c3b51a85121e1db8d3687830edc69a437b9a4e0f041bd8d18890b0f0468a4483979624ca23bcbc70e9d019e5e4806685c30b844928bda88e3296c65e8a5e88c72d84339884e88bb2f34053845188f2045a227c9e3152a2962221c7fb18ee1fe221cc3a705d910c63ff87430fb110ae183866d13b21982210c11b1799107678689311e1d0fd6777830b1de10fb66ef874b1bc100b65e68117005a04721f5cad315aa0bfa01dcbd7068e00ec1a743d7979e1f6463687d6877335346a783a18cea2f421c0cdd10612374a1becdef1be205ce3b2876717a605cc5ee43799bbe30946f0419d9c1638340ce878d179d0dae6fe83111bfd038e35e80e317a90da66de8dbb183e3642084c1091b6e369a084c3d502120d9e1dd8d7906fe35ac1dc8d5b076a352c1d0836b06f20df41c0836906ce428484f8cda86cf0d9c674436986d233da1c0c3811a010df61be8d0e86f30de468f436b86d634ba1d0c3a11a7904261dd837f03720ed41db8d8d1b1e35ec6be8d771ace35a46ae8d571a8a34dc084837186f60dc468b8d191a26341c0ea8d048213349c690810917990f561dd837f037236846d18d91078636246bb8d69078b35546a68c091a9d0f0e6c88d7b182e35f21e0c3c11a060c1468243c186e2341a1ddcd6d061e35ba1bfc1b9077235620dcc3bb07820dfc1bd83711a5234ac6918d171a32344c68381b91a090f061db8d3887770ed46a343b987720edc1d08d3a87730ed46a443b79a620c3469943b59a7e0c1c6a043a186d60dfc696436b86f20dac68e437986fa0de4686437d87020df467f438187020e8484f909d19b10e861b38ce687030da467a437f86d60dec68d436b86f20dac685437986fa0de467e437d86fa0dfc84e909b19ad0dfe1b38ce486fb0da4679437b86d60dc4684436b86f20dac67d437986f20dec84d909919a90dee1b38ce286f30da4678437186d633e41b88379212e4254668437986ce337a1b8c36919d90dae1b583712132425c669437186ce33821b5ccef06d32f246754367978a33721acc00918d6002a1a9c00918d2002a1a1c00918ce002a1a0c00918ca002a19fc00918c2002a19ec0091882002a002c00517f2001a188c00517ee001a187c00517ea001a186c00517e6001a185c00117e2000a184c00117de000a183c00117da000a182c00117d6000a181cbcb178e2f92180cbc9178a2f8a17fcbc717962f82176cbc517922f7a174cbbd00150b9e5db800a85cb2ed400542e3971a002a16acb3f00150b3659e800a85972cec00542c59566002a161caaf00150b064a18006857f250400342bd927e001a15dc93b000d0ae64858002856f241c00142b59206002a159c77f000d0abe3be8006855b1de4003429f8eee001a146c775000d097e3b9800684af1dc400342558ede001a125c73b00050906352800684731a8400342298d3a001a113c69b000d089634c800684431a5c00342198cae000a109c653000d081e3288006840b193400342038c92001a0fec647000d076e305800283ab182400141b98c0e000a0d7c0070c0a00120cbc0070c0600120c3c0070c0200120c2c0070bfe00120c1c0070bfa00120c0c0070bf600120bfc0030bea00020bec0030be600020bdc0030be200020bcc0030bde00020bbc5df001105d62e8800882ab169c00441518aae00220a7c48b0011053624380088297120c0044149862200120a3c30f00090456186800482270c2c002411186120012087c3070009042e1818004820f0c0400240fd85fe001207cc2c5000103de161800081eb0b0400040e9857a000206bc2b3001102fe0c38004817b060400240bb82fe001205cc17d000902de0bd8004816b05e400240b382ee0012058c175000902be0a88000815b0534000409382960002047c1490001021605f8004810702f4002407f8176001203ec0b9000901ee05b800480f302cc00240778162001203ac0af000901ce056800480e30214000406f81060002036c07f0009018603e8004809701ec002403b80f2001201bc077000900d603a8004806301cc002402f80e20012016c06f000900ae0368004805300bc0004027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f6a264c4c917b513ae2758bdc89d313a45ee44e789ce2f720e2c1c5179d06fe0df8bce81030c34040490783762f3a481c1c1179d070e0e18bce845f08bc5e9423184622f4a116c22d17a508ce1198bd292030d3c5eb434d869a2f5a1a4c34917ad23e61a98bb891ef0d645e048b7916e2f52422c84517a1046608c8bcc822f045c5e648f584ea2f5213bc27717a917962f28bd491730c1c33048b391722f523dbc8b317a917864578bd489fb0d642f044f989f213f45f3404d809a2f5a3d9c5030f6e37141b48dc7179a369c6d58d950f6635ec0718d7c91df0a6c13d48e397aa22c464e88b491bf2f443398b610e9621120dec1bd179d0cc653886bb08e10cae195833105d9236e5ee859b17ba05c438d48d981be036c17648d7918619cc37e48c9979a0aa402e8116918b38fc4038e40893b127417645bb86b216ec2f0411d823a2f323d8c7b11a49187630e9066917b187483243b9877235423b7c76f1ac122b65eb804700da0d22455cbd3014e0aa411548a997a219c4452cbd11102212244ec54b0a7a2f9a1bbcf6106ee3d8a44cce95110a3a5a449cbd110fe1d0c426488f9f6628bc7da410f97ae0d1c08783489117204c10083031113001418048879daa0a9c769487b9d463a9474a8e971d1230f4740486f946e2fa21a5c34b17ad218617d84ea90af2f5c427c34f17fa0d2a421c2dd0795210616e8bd8907f2f642ef883890772a3c52c483997b20e3c22283d2906b2f445aa8853109120c607085c304f520be0b788e717a520565ad8b5917d11fee5ed8b6116ca2f6416e84c28c1b18345f48b5916a91fbe5ed82d909e6131a3f5cbdb05ba15e426147e997a6029c3ccc59b04551e463c8879905fd0a9e4778bd5054e2f323f3cbd5050219723d5c217042a0bb23d4c7a90f560bfa3f2cbdb0932148c26144e589ca2f7238dc54f0e351f8e182860e8fc31e943ce82fe8fbf2f6c27885fc8faf2f444268c9710911d765e9875d10fe21ca3e8c9d913aa0bfa3becbcd084230340904779881210145f344dd94ba330452c41098fa21f4c1b5837d091637b41c0877d09ba04240dc837f077637346e783c30ef21b4e6be8dbd0da6353a3bccd551ad21de46bd8dbb1aba040c5e647799aee35946ba8d8b1b3a369c6d944dd8ef2361426e87d586d236623bec4dd06d21df46ce8db50212373a3e9c19d1c2d1f467158e290fa20de670c83791c351f4624587c39bd2154c2ad87b5833a3852245c50f0f861ed46da848b0efa367a3e1cdcb0f6f1ed46d78da68f6b122c6cd8d9907861ece2438d808917121c3bc8d86890f12cc3d9837b8f6a122c24387b106f51ed61dc8d528f671dbc6b147b19a4218fc69147af9dc20cf477147ad9e36001478e47a39e522594795479b979a3f9423e8fe28f2f2f5c3cd879717b640ec58d903c8f372f3c81d853920791e5e81d85372079187630e90630e1e418230ec61d17b51e06841835321091dfe845835921191df63bc8d8b09b21dbc3bdc37f1acd1de62608779094b0ee425247798ede35920cece0b033a2f543d68e0c883b3c3c20e8bdd05fa3c32115c22b17a51dde2f982ff12ae29623bacbdb091e17aa3b9cbd116be1dc63a488448edf35740548d5e8ed736ec6de87350e620c0a3b3cf5b1ede3dc43b2cf611ec63d5462a8f4c8ec30c0c18783008e9f0c2c18e82d1058d1d1e4258bd08e7f277c335866087170e2c5eb473b856e0bfa12fcbd116c2211a12acbd104be0954423429f97a2084c181829f055e211a39cc7f504ae084c181473790862f4212bc7f104ae1fd2399c38d070a0c02397cfb31f6a103451f8bd888730e8c21c4235846a2f4a38fc3f702160ff238dc2fb09c11c4e55e8abf05fd1c463ea8bce8e1f2dac5e8414797ae0d3c01d8bdb0996130c0a380bd06011c3608383008e131734180804502011c1e0b7822a8df725644af82fe8dd713cc27a83008dcf2f644ff8cb1140109c6138827b187e22ea372c9fb17b11b6e2e983f90daf28ec5208302892f1b5c24b8acd17b91b5e5608bda8a6f14dc5eb46d582b617f2365cbdb09ea056c26346c597b613d40ad84c88d832f54150818d0bc91af65ee82f309e61a962758c2909c91a865e98169047e08b234fca8f15362fa234ec2f3082a0fe234dcba513da1b3c52c45f393da17ca34cd0690b4241aa34bc6b513da296a30ed06120c618745b18bd88cef41a42ce906a807300e45eb46759c8a396a08fc11f1799199e5018bd88c1b2dc4306465f8cc617ea32ec27117a90d068268341209d196661c8270881b3ecc2068fb48caf0aa4090465582422f32329c8f50841046e5e68c0b023502a60548bcc8ca33e147cd464d9fde0cfc7f84647a0da191a325cbcd0542046a324c87917a50d0e1a190768c8f0d0c83a46418c822f62321c57b17cd19061e78c4707a118ae5988b008c5320043fc4625999e2c02311c801100a2fa2310d01f09ee408230ed0610afe418a1a1d071068641ca30dc83b10720bfa30ccb99178118564598cab117118365ba8be88c1720dc41a82fe8c131ad437c460797aa0834137460584720ab418146038fe2326c3f9460192622f722ffcb6f16e62fa22fec4c7188e1322139c27317a909be1378bd48bf727b441b86b50cc117de2738c4d09d117d64f18a9514c517ce4f582fe8b570d0c2d545f184f22f522f7c31b062a) (ReplayFast.packedGroup 6 0x2f5c2948049121908be1178c2704610b1616282cb17d10b3617e8a1f07ed0b2e16582cd160128be4608a2d8f0e22ea515cbcf037e308c0e24a2997b20b6c203848c944f06ac0d68438943711bc064843e942f268c4d382bb0e711e3e3c9878f05fd285624a849305d9284e1a48c45069928464608795117528365ec86711092090448b4a098afe15e45aa449d97b22f6c16e8915121202f441f449b89361272502c2cf1231280e17c89189403056c0e149ff97ae01044f949fd85a624624fdc1e903da177a4fcc16b122512be25784ad05d927de0f481ed060127d6070846f087d27ce5eb82dd0a6a2432387c5790ae51a963528bdc8aff1c3c2bf8bda93e32f3c02381ed120527be199833505d9279e5618ac505fd27865eb8a7308b22f62170c2e117ad27567df8fc1081a3e9c7c48f928f3f2f543cf86d10bc1274e5ee84f10b0e13aa4e6cbdd0b3605bc27049cb9f1e3ea24e4cf8f1f4526e67b38f7c883b10747a849679e7a3d424accf3d1ead1ebe3d787a292ab3a6c75849539d363ada4a8ce6f1d09253e7378e8a8f2f1e5c72d461d8c3a38da49dce1f1c6d157630e8e308aaf387c718441d883a155c49d855d1e09107620e8f3e8aaf253c2ab89671d91253e47f89591d6523fe44589551d39222e44589531d0d222e44589511ce1222e3cb894f1cb91e5e3b085558aaa391a3b0c61d0a2b1454719461d8c3a06760ce8e208067003c006830500be17bc0194087860e0334046820b010d1d561c689bf138e0e143b04751901a07e4445465f860e19ec32f469191fe1d522e7c8ff0d2112065d98b8685632ec43a840ed856203b2035c48100d501a62e78068890f121c4bc4781890e12ae6d584ab0f2e370a30ec48709db13b43c08dac86830d0430e496992d218724b6c34112d926de4b4896c936b406c81549b3a03a40a24d8d01b205126be80190109357400c807499d9fa625124cdcfaf1f8926667d88fc2932f3ebc7e149959f0a3e724c9cf871f3526467ae8f72931f3d7c7b9498d9eba3dd24c5cf5f1ee9262649f8f4892733af449c49879d7e24e24c2ce931d4d260e7488ea693033a4c754497f9cca39ea4bece671cf904260848e5292f7042472849799b5613b2243c977090e360a4bbcd7f1b2d164683d859092eb41e42c84973a0f641fa4b8d07920fd122e2458e3a8f67122c71c41098916042471e45178a2e388a245c9710f6a156c2a987b3091637aa4b8c5171c4d25be28b8e248b2341f42c84343a0de0d0a30ed05f0c3925b682e861c917b416c45e496ba0b222f21a0d039068125a681b8340929b40d44a6494ba06625324a4d02f129525167f0894892833f7c4a2479b9fba19343cd8fe88c9b19347fa493f9e16250249ecf09127d1eb6783893c8f473c0c49d441d8aba1e8c3d68f01083a3c423d6c7ad1e3d1e8e3d18f2c92733b4449c476f9d9e1dba443cecd0edd1c36765870c8f5f3b1c2ab455d92ce15743d78ec5110e3b5a3d7c7af1dc9259e75789599d32255674189539cda254672c894f9c8615567178515833a3872276cdc1095506763cb819d0aaa14546f18dbf09d906760ce8e0e8f2f36a43c0cd7f1b25127e689849e8eff344424f45918b221dfc3c090888eff1dfc84845918b221e5c3c090868f2f1dfc84743418682412c3cb904286830d0482a494d929a41243cb9040929b0d04829494b9296411c3cb903e92970d048284949928e1e6c7f649478c9a3fe24a2c9430f363faa4a1c64d1fed25064a08943083a3c624a1c7ad1e4d25063d18f34927f24fc4a0841d1e2d25063d68f24927f1e8c799493d927a24fc20e8f14927f1eb4791493d8f463cc249dc93b127a1074789493d8f5a3c8249dc7a31e5d24e61fa886f110e3b7a437c7af1dd91dbe2c5874d110e3b723a6c7af1dd51c362c485e7110e3b6a2f3c7af1dd1155e2c2852b110e3b62295c7af1dcd145e26185590f6614066f3852a8987067470944ab8956155c28b85011bc912ae0ce8e10893f12c43b7847d877212241e084850f610f4e3a68bd0869f12ac5ee849f15722f6a163c47d179903e61858bd7069e00ec38682c681d303dc5ed8bd901d203e41e985e7098521067d98fb50e5e21ba265cb5f17b62d945b08841099524ce5ee858d10c1054e184849502b2054a3fdcb5f0ff51cfe183873e92632dec5e98b7716fa1c1c5ee492f860e029404346d597b613d436a492d86160b4424982c692530c1c0468395010d249618481a102da054a30cc3590c3117ee18385fa886310c45e7432786420c9c227492387fa31341ff484d8d9e20942154121979a012c01781209097100460683fa84eb2f5432e8c3104e9175e5e8884d18fa212a293c44b06a6149c2d885d692430c4427a816703d2056c0c4411b8236047a2fec5fd17b5185630a8bd481830c3c06044e189c22f7243bc87717a521ce4398bd2909321245e84847908e2f4248fc84d17a1241643a8bd2867b0cf448247db8fb62f3a1e5c3cb17b124761a985d6916b22d45ea48b191622f5248dc9fd17b1246618582c68d1f02a45e5868e922f27fc5ec491589862f6a489c30902a50f261e48bd8879b0f345ec43cf879e2f62246c3d317b10cfe19f848c87a30f445ec478386221e0a488c307010d24361a38bd692170c140194345868a2f5a189c005062524262658bda898f131c5ed44c5898a))) (q (q (ReplayFast.packedGroup 6 0x16408d4c8d861a0c023cfc79f17a91e3e460878f1161320e5e88c75179d31fe1868415060131f62e6877c98f305b4270484f96c22112088c111022a213a63bc44f152a25743bb4c7597aa209c46088e298e300ac3be4c6f854e239c5e980a704551e7e473879e98d72f3c0ae890287a7056c27a84cc82bb05741e98bda98d33184633c02d0e3e0c02632cf4d1eda3ce44b348219042083c5e94c61979a049404e811c840338fc72081f904020c0262fc47918bb029c1fb4c5185ba2f6a626cbd705ba148c48640b9837a02e40df4c4b97ae0b5c480476382e61d8c2724c47825204ac5f3416382c6244a5d1c39105f228120a4c14906011dfe80989b1135e0d0c3bf9019204e252c4b5864717462f7a620c45717ad30fe5eb834518a20d32619cbd90792315c1e54be386220c0a560cbd916c20b82545cbd50d762e94471477f8efe2b024cec77f151525a63bf896893132f844ce49498efe25223cdcbe10f3525be1f6896e8f5f2abc3d747ad955e1eb249ecaaf12791ece55789888c3b0fb43d9451787da145a24fc49f07da1872245c3ed0915107624f83ed155e1072445c3ed093e222a2aec49f07da157247fc49f07da23fc758479787da127c3cb476187da127c3b0448787da127c24349b7821225fa4bec10912f926be3bf89b686831dfc1a0496d8efe25b24a6c77f1299252e3bf894a93572f8c4d7494597c626aa4a0cbe112811ace5f08fd5128916e65f18ffe8b2f2f8c80044758d661adc17f42ab8b2e150423a82ab0b7213f2616c6b30d6e0faa614c5090a6e1892613c2ed0872309617c83f6983f06840d182ec982f2f5413b8c1d0be106ae0d581ad05d9303643d8c0b9cd239ca44dc89f11360c0a300c2fd0c0127764ee89df05fd30267b087551ec50b0653882c0882f2f5c01f8a12881f103c20b8be697fb2f5c1ba804506992fe618e832305d92fde5988ab114f12fd65ec84490c812cd65ec8f8b081a2cd25f9cbd30b3605c41164bf197aa0a6c06388f497df127c1f6876117db231433a4beb94e21ae452d4bc992ba25ee54a8a64904320845e8410987da25ec5f58e2d17ca2f240844beb8f6604225f2c1f11c312f8e56b8ffa87db377c5f18ddf1bc22f941f68bd097cb05745e74be397b60f4c6f0477f9662411224fcbe3093e189c3bf4be3979e2f5c3bf804f093d2abe5578bd697c33f6422c8fd697bf42042c84bc98a2e122a5e3cbd5018e0a84562403d818e066401e4bc58a86147a5e1c8c51c352efe5ee82fb177b150c2704bbb8eb220343fc45518aa215145804a0183d22802360cbd5018e1b025dbcb1d14520c025dac2f3080e212a5d9c05d17990866224843e83ab08640ea82fe97630bec235840094db29b45e9403d80be00f25d6cb3113452ea64f18b9a807b00f44854b9b96f6220a170cbd905c20b0633986e4857b0b0415e891a9733151428f4b958a6e2f6a5c8c5350a6e2f3c3c88624950f0b4c17b4a7783322f3a156c845055a2122523cbd1119e29da17bc2f712311166523845917ad291e5438bd88def0104485425597a22f4c12a8a46840b081c10286f6971f1bac2fb4099813202222c1c58317152e364428780971715d42b94b878ffe1d642214b81a0d619dc5bc8bdc96fb163c2b94b778142021a576cb7315d92db63ff830296d720043fa4b6587b60f643524b6386460c745704b5d871a0d125a6d01720492d265ee816709ea17da446ce95111a3a5a5a0c53116752cfe2bd85aa967b2f4444086710f012cee2be891c966b3e4c599cfa71f751e065e8884719262122243c48706d21e02594cb5f17a12c967a08f54902f38fc40b8e4088c71d0c4678462963b2f64048840b0c8107c671f81f11c812c667d9841b1f69167e2cf858f11052c5e5ee84e5189613a258ad009202d2c465e68b0f814e045a585c97112e92c1e71f88131c812c0e2ce858d11052bfe7358e72855f2f4c3ac87f9055e192243bcbd30eb221dc15787f895fb0a8413948919d2a224474b46d79f661b5c7da4aef9482245a120c2410452245a576cb2d0c312bae17c84e095d30a4c1528a8895cf2f7411684e909e21bac277823b17cd2b86104820b05d92b76149827295b3026c0604acf934e32cc4d44acd8e820bfa562cbd505020634139428797a221fc1434ac39c7e20347204ac197ba404c31089b12032409c545459f96ee167c5ee4ab995722a262788a88957f0a1413f8be69107333c5aa487d90fa220a55ecabd17b90a1e5e8828705021d1c3a18bce957b0be43524ab5956a2f3255cc2a3156f153427e4a258606174c4938a24956b0a8408b488391062fa2559cfab1f7d02260448910956306140c081fd0e712abe77e82df1dfd2a865ea82a1034a09ba54fc29b0c0d2a4e49389ac95232c145868be8951b402c80c9026951726dc4a5834312d625c432389748d831b045ea4a8989de2f9a360c2810d812a0e440830294eb29d45ee4a8185462f9a53fc29b179929f67398e8894f318d459889a894ef1d0c4224a7589de14fc2744a6d91021a0c4824a698cd222e2530cbd504de30bc47a4a5597a61d64523c87f10ed291633988cf0df128e63c587a70fce2f3a519cbd504fe0a442f24a31918e28b250fcbd30b3605c445549c5979a038414d81168aff2db42bf8bd881a727144e08be8819f033c06982ec85bf0b8416f8bd88597) (ReplayFast.packedGroup 6 0x264c7cb89971f5633b47df89b11a1a2a344ce4397871e0e5c2384ab5979a019455a4ddd918622ea57fcea310f6226457f4cfb979a01943be4adb8a6e2b6c56b89148c2b16b45b382a70c29226e31a8cfa90ef226c5e842af97a60abc64288769a0f257468348199c7e20647204ddb9ec2271c7b14dd99d4239a44a84dd792ba18ec4d14dd5922a05760ae8bd09ba72f44336882d108931de31a88030fe91b465d2817b02f21b4463b42318c2e0bfa05acbd3053608c405a822a9ba32f745de8543016e13aa6e3cbdb0fca148c05ec0bd1211370e46a88449b830a6c1154bbd977a2f726dfcbdd02e2325a602c09b180936b6415882d05fd1e0e3a1887f0ffe1e0a6d5ca7f14c117d65cf895b0be914e629b853917b62c245e74c8997aa2e846444da9814e11bc1fb49ab9d862354760448b9356122c6d1cc371c69122e2458e4c986f38fc7208c371c5936867bc8f7713b70e5c4ed8bd89b272f444138b610ce6057446188449af31ad42154d7391ce35c66ad8bd49adf19cc52286f9179e230c0cd8bd49adb1e84644410b95762f6a07ec0fd02160f42414c82917a135ae33588b89ab703845e64d5997a22d8440f87809aa72f34237802c9aa32f5c22282dd0075353e5e88b61119e20ac3a047cd8f921f3442244a18f5612844894d4d9f2e409c7d590191f7e343464e4d4b9c3634b45e78e491c9607c471685568cb32f5432c82729a932f645398916995f1f446574a9f953e2f52454c8a91a8f0ab41814d4381c617cc52c4d418fc21fc269fcd3b058e34f662c8b9f198526163f189849a770e5c4eb8bd89a731bec65a4c3d88962f9a4c2c04f17ad26064c289811d2a3a5c7468e81187a39fa573cae717a5319e5e6843908de319a01bcbdb098e070c0de80370dd509c613888b0931326242cb46b38d66165a680c6b312891c3638687ac8c3b187472649ab8916393a2cbc597135524fe2cb900c8f371e6c7db8fcc927b24f4557893f1e9532e649e8f4695b324f47a2479b8f3616e24a0cfd1128120460728d00901f10345ec86d71022203c42048d591aa2f42071c0e31799126e0108ad886570cac176849b19712e462918b90941b28345e84d3586520e645434b298afe2ca2652c57f194928065008bce94ef230c5ea88d5119e29dc1394a398f4228e2166c59d059934ce24982f913f904460888bd685ef12b417b4d31863e129c5d14aed937e1ccc4e38be284ef09dc5ea467b903a199433d88b8925f082c07283a7125d2a8e5518aec968311545a04d2f89260e8c17c874e9427284c5eb4d2d92de24ea695c66b0d1217ea694cbcd01360472684cbdb0a6e34225b3cb6717a5349614d8bd292c3258c4b082fe9a432f3408f8c190231347e34b83ea8a5b14c42968be69a3b2d845aa4d1b96f62d520a8c15117cd346606c89108e831d044224d178d76345647388331461343e5e88673119e1dca686cfcf1281342e031890a8a5f2f6c2978d0989de2422683c63b142d34164e88b611a07207c5cd4d0181ce0bb267fc627121933f606a810099f7200c3fb4b67853616b247ccb6711f12df61068b7c99f317142e18cc299ef0aec18144a395960bfa250c4a109460bb2650cbd11942211267ac473087d33ce072891099e32f3414d80e108e60472677c0d901ba0bb2601cbcd023a300c08f4ced93122512675cf391e810e2e66e838b17cd1e5e3b0879719d319d40f88e2c980b2f3408e8c050ca9339e7dd8ce58b723f2c3cd464b979a01943254ce387e23e7a117c22f17a531b637e8c6d0dfd2db64018b6c99c336f46dd81331799329e3db8ca71161337e4ad8cc287173d841c58f6299bb3d8c7b0838917ad31567b08c551ec50fa61f48f9e975f2f543db88b1054e329c1184a93952a2a4a2e2c5c5175e2f5266dca7114c907165e781c51802070a644cbd50bc2322445b4cd9920a3264439457f8afe2f4266bcbdd09ea05a458b46bf8d7e35f466ac4871b4d334e5e6829b02390e7e35a8669103a0e7a668c19503320bb2650cca10e6d051652c8a5b14f61a7a0a0ca89028205143754ccb822a0c02664cbd31cfe2264662ce891d3d2f7e5e88e69113239dc4c18e8d12723a8c3d98eb91322221c328893d132e3d144c48f59128a3dbc4d88f83135e3e5c1a18fab17be3efc3238fcf12d625044a58a8d8b2e2a32645c44f191617d2661ca6319162962160cb61058133061608bd895b3173456c489397a2233c4494cbf8ffe1d643fc439f93ca1a2445c42f7873e0b3c18a82f6997700fc4864c15825204ac27c85cc90f73a9443d8e7f1d1109de13b8c1504dd32e617a839113f932de06e890a996b18ec3c4c7891967185c3f14891858e00b2446c88d11220c0a658c9d7195f29c452d4c3f93c230fa383cbd30b361c1a656c0d919552e065c086998d322f4a621ce9511363a5a421cbcf050206fa3a5cbd70696310c1a44419883216aa0ffc9e114e22f5c4218bd883f707ec0ff8be682bb05743a58bce9957028c48840c5818603141764ca596c22ca2456c10f115a0c0264ec5972015326e17d884a992f2f742a284e0992b2f742a284e899271b4436782fe9827045c60981188f1f2f54368878e990705646414c078c02212a16fc2df17ad0f365ec848d180e0f32648c2db06012ca65ec8c9105ba2ca45ed4c9197b2115c246478f82fa05e43c78bd4991f)) (q (ReplayFast.packedGroup 6 0x274180873301d509267a68bcf13ae2f645ee8bdb17a22f342068f8b1a7618848028b811b423e7c7b189a713220b1c52686511f8e265c676877f193a34347df8fab1f2e3e0c7b78f5915b237f475c8ebb1d5a3aac664825104da09742cd80a7023238220b7c59509f9040e205809d124503d65eb82dd13e60d541a240ed97aa230c47140eb8dd60c4a074c2ad0ea902be5e68b9f16622b4c07487e1160214e40718ad505fe18ec3f18427158e2f7455d8bdb01d6031c064804d14b20b1c30d8bd30b36029c05780f5018903ae5cf8b3115a603a43f08b010a72038c56a82ff0c761f8c18284271afa2b1c5ee8abb1f3e40b46c8878917ae2f3c70d804f01d6029c051809d0206369c5e98dbb090e352c076861b179e2f6c0ac801717ae03840ca8cb112062f6416e8def00da0d12076c5170916398c4be8e7f17a62f5c0278f391afa2b1c5ee8abb17b618848028ad71702368417682d11a5e1b2c48683451f8e11c465887330bde1bbc3748bd91f163d8c7a6840d17a239a440f88991cee395c4c18e8d1cbe1e5c7518e7312a2261c66489530f663aec386876f132232e47a086510ece3d544cb8f831ed633b47cb8f811f562cd44ea8ce5128224fc3bf9057168e18543f540eb95a603a43f080e3173e2b5417f863b0fc61e245e78bd7009e2cc45808539060a109c5638bdd15762f6c56b80eb179e2f5c027843d13e6243416f82c117a103ae52c847119620b1c3778bd905ba1b544f9834517a20d540b78bcf0daa2f6c009801702b20cdc2fe833901da03ac0ca81bd1206092403681530bbe135426b83f882df05147068391124638042ef40af809a2f6c64180af18ea2f42057cbd302de166c5ea80af104e2f42057c8e30bc2235463780af0379186e5ea88330f3d18560ae8ca0828b2f5441388e281d32e7c0718ad302f203a45ea861b11c603de4618bd081eb2f5c16882f9121a03dc1fb40e981c62e7c44b8b9f15aa2f5c0bc80e3158e2f7456b8b3101d21e2c5808539161a2c1407a8bd10cd229a446780a9110e356c5e88b9f17ae038c6a1883b179a0b1c54d80dd028a2f442cd8b0317a61afc3fd414598ae0be443e814517a62b8430a488797a21e04443891e912f2f646588d5a910f05743fd46bf90fa0f7e0ae891e85cb3d843998f6284d7029c62b40e981d203d64168bd081d32b1c5ee8e1f0d7e25bc2458d4b1cc625f45e7840d173e2b4c56a8e0f1b2205e421380e31afa2b1c5ee8abb200a2f6c56b8b811b423e7c598860b0cbe395c72f8e7913022f340708fc71a8632bc6d382c717ae3ce47c58e21173e038c5698ad502f2182c5e680e1195e3e2c79c8bd71a860b1c7e386bf12de122c6a58e631cae397c73c865f12fa2f3c2068307084e2b1c5ee8abb17b61884809900515ae2e046d08f9f205a14e40748cd104d609b41c88d331d5a0c545e88e691e9a22645348e730152384449190570816384c44340e995e605e4569860b173e2b5407180e11a8632bc1638a9b17a219a453480e91bba3ab2074cad715762b1c5ee8b9f084e2f3c29c80e10152384482b8f390d7e25bc2458d4b1cc625f472b8e5f1cf226045ed8e691ce63a3c43d89870f662f447c580e308e20b947e38af3081a18848099005170236847cf902d1d7237f456c80e90afe2824581886d16e2216462b8e7f10920bec4658f4d058a225a074cad7084e2f3c29c8e1120ae2f6c5eb82dd17a23e2c79c80e11f8e30642068621200a36847cf8adb01ea056462b8e0d0b360f7c66480e91d6a0464386824f13250f7e1c889fd05a60f7c2464e218a6a2c043d08bd11cd23ab444c8a691ce637ec0548e8f10f61ecc7088eb920ae37f456c8e211eb23d6c7a68f4105f61c3462b8eb50b363322710ce1b179e2f74310902d131619444cb8ced0efe32746868fbf1f563e5c7c18f6f0ece3d847b18f4115da1c346708eb50f2e253c74f4e1f97a6166c5cf8ad502f2038c5e88a690152356c6a18bcd058e306406e8c5705f233bc57087069c3b3dbc3b38f611ec6376c7a089bf1886385e3868e159d3e3ad2709cf6115da3d8a6eec8e71bb938465ed858d0af203d462b4119979e011c0df804b005e0462707c0c71799109e07189e1084e11c2706ccef1799382e20d892297bf15c42b6865c91430e4417648979ec62f7a07acbd717b22f6c16e891502b60564677839101ea353407c4145912e22840a24c5798ae0fda704c6d51c05315e62b83f89c0f01fc1804e05966a3392701c5df176a0ff404e83009c0300c40308d2085830b045ec4d47914a351a454cbd1103e29c45b08673040a22a26ffc159122937d631f805f135135361e5807d091926765ec86731be924e60b781528e1b26ac38648879356260474789391d461ecc75c8991110e194456c89971eb233b47b789b11f0635344ce4bdf93562f7a3d7c9ab0f5d37f64d58886930f26ac4c34dfb935624e220ec9ab083937e65e6846f071e37de0538923005a177a6facbd916c21b926f9cbd90602177c16b83d09be31c1c1048bd29bdf2f6c17681591bd12f8e5f183008a7314e45eb4de997b6285437585fc85d70bac48c4d4f97a219cc6a74de781be0174485493397ba0bec49980b709c137965e68de3814e334a6f0c40100f20fda4f7c43905da27bc5014ddf888a0e3c21f4a8d8be60c2419549939e823d6c3b3898b1f06) (ReplayFast.packedGroup 6 0x35c5e685110a1a275c5eb8bd10ce61afc4418afb0fae151c06b860517aa0144283850b0a4e35c435f8bcd0a2214344eb8bd708222f442b186730fae1a5c122884502ba0ab41658af90a262ce42378a711bbe029c15f8a0d023a2714181863f0e6a08141b28a4f134d151e5e9885316f221545ee85470be922a618783028eeb0afc6a3469797a219cc4418afb0a22144c2868b390cb20f4c5e985f58c6a351c2378a711bbe0afa2b1c5070a22144c2868ddc8a4f2d845e844118a26143428585110a0e2f1441443d38cb209cc5e982a710aa1fc206bcd7100a218145ea850b0a0e144c2868a610cba0a9c46a8bd116c219cc5e689d705362f4c40f80d70fae2bec4418bdd10b221542a3863b048317ec1f5414d9c221bf20a5c2bf04820c0a06bc81f16f2220a028c60517aa142c28385110a26052c53889d7173e2f445b0867301ae15c42b48565158e2f741e985f512b611c46618a03179a0b1c3d5805114e2380c48b8e59066e1dd206bc50d0c0a05345e8867316c2052c5cf89d714e22f5428585070a261f9c530865d02ee035c46a8283158e2f742a1853b0bea256c34b8beb179a2a7c5e98ca102ba10442b1852688232f4440f858d12b62d844eb858319ca2f9c15f8917082222a46a38c0714f1014601c8051196d149e3898914829b052c5cf89d714e2038c238414b905218145ea814b0d7e08541068bd31ab6159410b85690a82142c28385110a2614345eb852713de0104486844513ae243422c8bd10ce6053456e8bcc8b0300e4710414b8a8214ec3028bd50a16141c28885130a1a2f5c2938d7114c2197406b83a5029616045c54d718c0a35c220ec41d13710d560ae81c2829b24341a5814d17a20d540a84e598d721ad438944cd937e0c0a20cc29104e50d565448909099a2da4373815d08322214423414b97ae0d545f38901029610fa293c2830a4d2b765ea827d15b926f6440887f10fa26f41814e578c762612293c5770a4d25ae4b5864682a324341a5814d02a139562ba857717cd181635d8bd10ce6230c4138b611742142c283851114e2275c3eb88450c0a391e57c8cb08c0b2f5c16586f90c0a2d04222890c80cf18fc0334da18b3620a65638bdc8f2f30f441446ff987a1bfc3cb4bef987a1bfc5f749b99b4226e24cacda1132919466d08650893f1bfc24f441d8dfe30f420e488b8dfe30f4445455d8dfe157247fc6ff187a23fa3b0c6ff0ec1121e37f84868ceb30f433a49b7987a26da084cc3d021239167328e7c868719dc1a146478cee191a721cda11f0138ce61e8e609c5f30f472f4dd59b423e0a4bdc95b12f51f5e3eb8dd49c4301444854e1f840a29e2636c2bf18d9181615f8604950721fc5414033808200ca708c4591219037e02080df0065375642485d70afe3752706c0411bcd382e53882be9c0305744224295852a04bc694491397560cc20b0c161122525ee5388bab0d7625ea6fccbab0d7622ea165cbd7089a0b2a6eecad7158e2e645ee4dc1905e31ba6dfc59b1b7d33962c6870e92a7254c3864cd582e61fc2666cbcf00922f3c0ac8cc58a6a06f24edc9db13ae0f4265dc2f907f532d60418061199532462d28a1299072f5c29a834498f3275c68e469998aa3d3233bc6990cee2f748348b8320d525f661e8e6112f921ee747887a92632f34239829b138a017c1768ae112612b8e0b9859d15c62c5a63acccd16a920f6442824317a5181641e88d70df2080c3024acd8c2e2b32636c8450c0a212262fc15913f131765ec89cf14e2245a61ece550d7e395a606cbd31d023a34606476f82f618ec3b7404b80960c0260cc04706ea1d2a5f1cc9d20312e265a0890c9703115c65d488788ae221a5a7c9550f5d264e5ed82dd13252d06313804f179d021e0528395010d28ee1418b4093fb2f5414d8cef14c1264e2bc8908912f0b744804887808a0d4241dc6b912ba32d2414c6ff118a2f3c1008ce10f2d208674a823f1d2d1fae1218e691d2e39cc662479f97aa0a6c0708a608edf1bec567476799aa1bfe6bd8d7d01c51afe410882917a91a3e0538dc08c372b647ac45cf85da02941fb44d597ba12bc17d8c7888ab12bc492445384422164171868f170a173c5c4442785be0b741604137826e0e1c19f43f3806200ac1a543658dfe1bf4636804f11aa06f21aac44118790ce65f58d1e866f0274705425196c2207c581424f882a28ec5f142498152029c2fd8bd282df2f3414d8df882332f6c18082db0bd503b62cd8c5c81d732442ef80eb060103a617d859b18bd02be5638bdd15762f6c56b8b9f15a62b5459880e3015e34ec4eb89ed0be62d445a78b4517b21f84182863b0fc6415c5808539179a1e245eb8bcf05ba261436a8bd101da306406c80e905f611e407a845508a6040c2d2834b0bde0c541b2819502b237bc4e98903037a07ec127816e81d32f340708f3901c635f46d3848712de122c72b8e6112fa352c72f8e7913022f3c4eb8bd917ba2f6c5eb82dd1cd239cc747887b130e1ecc36a8f8b1a762e7c8168f4d049204641638a5d13c21bbc37480e9068904665e680e11f8e2f3c5ee8bdb17a210348028f9f066e2f3460c8bdd0c422e046d0902d071a3d844c88651132e33b43bf8c9d1a1a3efc7d58f971f063dbc7ac8ad91bfa3ae475d8ead1992094413680a702310cde36a8bdb05ba177c704892307e6)))) (q (q (ReplayFast.packedGroup 6 0x2fe402086f706960fcc6654151866e0c02086c2fb1715037e5e78bd51d6e170c06f820d0f3e2f3206fcbcf10523adc06f83a517aa170c5eb8bcd12b60384237844117a616345e88b390ce606dc35f8215042e3a2c5fc86db15ba280c4fa8ddf0f56112c18280410dee160431f810d07ee248c30084d1134626a40a88a7117a219cc5b487130dce0afc6628337049e28fc46988cb13861a7a0a8cbdb151e14d40aa8a4f02a205dc53b41b79d6e0e945ea85c317ae2f345388bd10ce62f3c41480df1e9a3ce47568e691b4e121c6a58e2f1ce6332475a870d1e823d5470d8517091625f47198e77130237ec5e988991cfe3a347518eb91bfa24f456c8f5913163a2470e8dd5132a03842378441158e404c2c68f9f205a15cc5b08a61103e2e7c15381771d320a4c2ab8abb16962f6c8028255141218842c185350aee3e2448b838b0d963e5c19b8f6b07a63eac721899713aa3e4c6808fa713623eec4a08c9d2032409c4a5834106862c2c32388bd1292409480b90090f3627244dc89670f5e25544a887970cea3a6c0db8e3e821b0c145e88673015204346bc8a770e262f6c29a84cf149d06de10081b70fdd11064148eb717a60e942c68bd109b612445ed8bcd08de398c1fb83050152327c38940df874a16345d882fb17aa170c5eb8317179a038465589f508961104761858d074a0bec65584ad1cc6334406f4ec394063a2c56e8033113a1eac0aa85729cab395454747eb8cea00143f58200827336f409c8dba9d6f29c44ad8eb69d830d044a48343117a25cc32385909d6f2e7c19c4caf9196034a64fc81d1af12a3e5478bda984705fc6574a8f9212308c262403381ba00ca533ca67151e298a62fc18b18bd1b6e5fc86da97ef04ec5fb48b5993e22d2742c8c31d0a327e64f88b2941b28345e64eb399a21972758c047190517d611f85f49d4b3a0474f8dd91d4a310a757c7af12aa090e74a8e971886090c11f88889d532eac144c95b198d07ae0f582889d4f24fc80c4e6d88d60c5c52246f996821be213dc27d04f527067b089c11ec51e5e6c88e1b1cda19d40028796899b3d847b18ddb09993a9658386749d3b40644a08c9c998b2f4440e86b51a8e080e10186f898cb2f3c1408cc498ab390c62a8c649d372f5406a87e68e231c445e64cab88de32aa059c0b3162d33165e7804919893a660f18e2c9d27050c0a0403d865e00f2748c3110601133e26884cf09ea32da731c46f1cc53a2e0cc8195087239bc668486d9d7237f242ec85d10da220a743c199032a173a742c81b118622d2741c41b049d398e2c684db1cc612ba73ecbd700921a5a612c58d05da17246124e7b80da332a724ce491c5d331e6638b009ce314d40854e6f97f2280a736cd911c362f3c33a86ff15861daa733c1951271173e21c85ce9ccb0dbc6254e63875a32aa730c09d08360fe272fc7511c8139767b58e42908701244214e598aae19d2657c6b5195d388640e842a9c230dbc1894cab81460fda0b5c16b115532264198c8891b323646554e0b8cea39d256dcadb1601380633a89509bbb11bc5e64d71929222f4323424f9482093a6b6cf6b1c863e4a0a2c8c302890ade71f8e4104020c3c15b4d5b91ce35b269ccfa719cd349675a870c9a1f0c042d2831299cb19d473a8e88996f10046f0814898ff2f5c02383750695304e05380b497ef04f45f34b9b814e232248cc2f512312e2e6f085a481b7036c0518116961f26fc5494289851206fa523c09d18050d56424884711aa0d52522c3a5089a035421f4a0d814e304a471cbcd058e2a5408e85cd196a041c1fc470f92ce26e236dc3a5089a27d234bcbd7089a243230fcc13179903fe74a883d1d2d01460288bcf01fe20ec06b455f97aa1afc40f8d2504dd142e5e888cf148e283418140ff94e203fa138cbd517421e5441388b081ff01445e780ff119e2f4207fcb8b00a22f3c5878d0f0a16141c46f891517a219cc5278b61148e353c3c585110a2614345e6846f13ae1a5c47180e113ae11bc6878bdb17a22d843398a470f1615941d2855f0e1e10fc7058a0d173e0c0c138861f01fe291234bc883158e2bd45ee869709a2133c4f783eb0e7e02a451186db18ae245a5c5cb9f1c8d2c3e0288bcf1a9e2f44289850d0d7e209c416881f17aa2f4c5878b57973e25846584b0f979a0a6c070826e8d1f1a3c5e94adf96ae220a54fcf6101a63d8a548c3a5089a286a53cc29917a5238e5ea8ba111c5293e48484c70afe38024f7c1791a7125ee5e787ff0e861f6a49acbab11ce22ea401cbd517561e54458474991c223cc5484711988e1df237ec74919411a5e5e788030c3e1c422b1ce2d0ac5080e10186fc80a3014408545638aba158a302c63b0fc517d641e8300882b2c641808fb3082a3ed22b1c67517861bfa2a3c9cf12f5104634f8a6487a73ecc7da8b1918fe1b5a08ac11507f10ade406881306050ac674a8e9e80a30144125ca7113ae08165cf8af9067107162378b0e81af1ad41f5405180a2141c285852701ae1afc2888d710a1a2f344eb8af911062bec302851316722f5c2088bd10ac619cc10288d5119e19641398bd3054e2e6c5bc8bdd08de29c46ef82bf0dca07140c18bf70c6a180415b848307a61fc449a884704960ac40ae8adf08ed07165e88a83108e057456f81c5006e2eec454420580a2141c28585271ae2) (q (ReplayFast.packedGroup 6 0x2f3406282ed00ba1df2737ce6f17a13a160b882a9046d0cc64eb833085832f644eb82c09cdf17043f54089812a0222736cbdb0a4a37fe6ff8bda990b2f340928c84828f35340a34165979a2f4c05382a902ca31a2685cc1f1a152bfe7398c0d1d1e2bfa37ecbd1119e1bf2425c39105f2212a731c59b080503b621c80ec9bc311ac17d8de083d707ac5e744a797ba0be425388b69cbf0be40764ca797421ea46534e55888a0d8a523cbcd024a291a3ebce810fad19f633e88b8840308044628bce9c9702a408b48ab817e02dc116416597a60594455404b945602e40254e438bbe0f32299c533167510865ea829b15c2298209acbcd0dd62a2402b8297026a1082717c22704520cf23ccc6eb05e213aa325cbd302e21e6205ec0bd1229112e5e680650c96112c2104e1d814608aa5aecfa716ba252a48cc3a312312a06328899685230a445404d1d9512139a68dc8331a3532565ee8171192922c60d285c70a3d11d623a88b08943209c68e415f82ae057c2504e0d8602169402d836c819f033c226843e969b2f74809862116991d06411874092672f742c689329bfb059c64a4dfb975625845324df99a5a231472444d597ba163426a4c05979a04946024dd997ba059c27a8b169bab11ac21f4dc3979a04946944dbf9186271e35d88b0931b271c5e8488d9e9a26444c68f611ec6376c7ac89bf15b222346d4ce9f1269352e73782ec984f1d9c6a54335866a309a6bccf6f12f935ce46a8d469ab72d3c44c8bd09a9734b4724484390862f3a69aca2b18d6370a48cc32912312dfe4eb8b7e937b2f5410b80d914c126ee4dd89bc9a6711d43734cf5854e35cc5304ccb9ce633225e4c7a11742230c616879696ff2f4c6658bd1073e29c45cf83eb0d722f2254bc8e711ef1e8464648f3952e2dfc47988f6999b18943d283ea9997014406b4c9f8bbe212a2c8c0a312450d0e1a18590991f2c3c1814c8d918637e2642c09d023d309e1998c2686ab22141aa4b8b97162f4262cc8130fe5309e5ea87ab1d3525067dd8940984732e47ac4c199f7a25025c5c67311860ab2108cbd30eb221fc5c5416b97a6164c108816a938f19cc4618ca092eb18d44e38ace85972f5c19082ca92e325c44ba47eb97aa209c4618a8a85631fac1584b8b8c92321452a480b99923492404c80910162fa25c1c31719e92e06243855687633dbc4a443af97aa0ebc1d888111d652d767dd8e9d204d2c8672e82e91bb6259c6218b4e87e70fcc5ed4b0b9f5a3efa56ec0570dd529de0538c02947f40947604a039036356a3f5ce8117a63a943f58dd893df397c71f44d58026003c26a44a1802e004c2504455842a004c22a49c382f2308a4c3c987127926e66fd893c932b261c3d949739bf61eca1a1c34312e525c61a1897092fb37544ca49539baa3e624a4cdd51f2d187630e8e328917122c71949359d7637f2489ce4b1c5d16862ce8bdd170616845e9450b857e142a1a0c0c706810d563c0835481b7036c5e646e78dce2f522afc8270abd05ee0bd89ee91ff30645eb48bd97022f5a45bcdbf17b91dbe0bc876e916b102c2cd838f08d6027c17d84028937007c24d4493892634d22fbc5f717b91ebe1c88d3288ef057423b4033833200ca269c4d30f5d217647388b4906b2f340938c8e86830a041a0418f8646063a348c691164120c60238b5c8faf23fc3d7418f831e38323cbc8e7103622ea03bc22b00ee08ca3bace9f12a50a5614a8bcc8e270c442e9470d841a0a6c41846e790363a1236dc6b50d720bfa1b1ca9519bd0d861b08363022d191e33a894e89b72f5414d820d14c1134e73488fe899f2f542e184ce825b04b43be44cf841a1e7a256cb331281078e0f281e30ef90f4e6a58e2e85d33db472140d781ae2eac5eb80d710520f4c5e88abb15ae2f3c5ed8535104e2d844418ac716062b5433988c3185a364c3eb8845055a11dc171875309021e8445d883505d22e12225c2a7116d108e2e68c0287a72f5c2118bd11052035c56b83d30896209c267444b88962f4406b84ad17a5133e5e888c30ce62f3c5ed8535074a163452784d11b522f32256c81b1186239c6fc444b8f42035a220c5c31cd9108e06b8b390f423aa21f9ca891ca90f4e48980d6868333444774255858e1372120cbcf0502065466641778f4224d20bac20b184d05560ba815517cd037e08885cc81af05dc06f8829179e2f5c5e886730b362d845ea8a7101ae2aec5ed85351d6e2f3456b80e1014e0a6c23786cb02de334c6a989170d3a0c04730807f09be08b206bcbd1173e2b5453886730b362d8442e881f157617ec120888301ae2f6c56b8961060a2fac42d8a650a6a34bc12f82c715c2057426384d109a6173c743815281af1ae406b4251996a1734179884a82ef2f444148ad71d6e2f4c5eb825116c22f3c339817718b20e3c55d8bdb0a6a1b2c211843514e2243401d8917179a010421c81590fde131c18084d11cc1093e5e78bd70a6a0a0473e8ccd17f105de41480df15ae3adc5e98bd515762f3c5eb8bdb0a6a1b2c6978bd10ce62d8440f888304a229c45e6846f02ee13441798a8f098e05740ac825f10b2090418282ed0146248c1df82bf122e2a0c19b8c8c82ef03842378bcf17ae2f6c29a86cb1a5e212c6558de11d1605dc0ac87ef122a00dc18083bf11aa0c343ba41b785e60c020bbcbd705da) (ReplayFast.packedGroup 6 0x28dc7da4d29979a34a404d8eea9e272f6c29a8bd905ba37fc2228d530b4e051a788c9d109413c3e0c782ec9e1b2f6402882df0dc938762d08b7b1c39149e5ec8527122d2b7e5b88ade95bb38b44628efe85672bfc436428d85660a343fb4293979a13cc27a85cd08de1df46308adc84f70a4c13d4f0b97b6123c365402f858e187a015c02b005e06fa175c2eb12a1263e65b84ea85e32f7417884f309cd03a64f18d3b01d1262e4c5898f0d323d62784ce6915fd3c1e3b385569e0b2eac6df4f038b9a13ec17986a48247049404e812285630ac469240fb979e35341e589f701f606fa665cbd51d5a332c6924f01939e336a77fce351c913bf6436893519963aaa609cc1317a53be60548689179a11e462b4163892a058a77ac069143528b64738a2c9c232f5c19288bc82272f645ee83010bbe0bcc24681130d4909b6011801d04d9378e2488b7c982b2f342378de28ac7158c5eb485f8fea217c3fb4a019bfe2fe2227cc93089d13565ee854f09a922a6598895b160120be18c8ef885132cc414447839d1a3a8a381c7590f051a3e40c88a885eb29c4339870285af2f4c2c9868e84db177c16b8e1084cf0bd4502420397a22f644eb8b61040509765e7853514022f3a0bbcbab04ce09b460a8bd7179a03845e88ac701b209745ee896501c63bd441380e314222f744618efd0ba220bc0bb87e89dfb038c4b280af12ca113a77acef50ba2113c0574efb96b22dbc4414a01940227ec2ef8047145534562bc85d8982b20a460a8bd917a2209c5e68bab04da099c12e80e30f5e33bc77a8a11105e34543f44ef98a462f120b1c15702c53bde2918b989deb2f3c49c8bd3152e2f4220fcbd708ae01244f943c997b215ec20f83c8829b1c040a64e418a46014428f436586ca2f5a3a0c74117a130565e680e1066105860ab816089ff258c3f144fb982a13ec27f8c46870b0e145eb489f814e2f323a8ce411c7e3a5474b80ff113e1d42779cbd70a520c6447f43cf97b202441e74aeb95d62f72628cbd90afe2d7c6288c329ddf1bdc5a74b219eaa39745908f628def03fc777453b97ba14ec27784e68bb316342ec419f833e0c9437b4ef182da17da777c89918862f4c18688210601342e068803f1a153bb603a8eeb80fe08b2454c81711520802774c95b0f162cc456d4ccb841a2f447348cca9dcf0a1448e4ee597b6056424a84c688eb2f545d084749dc72f445b0867310913b8614d8a0c9a370a9c488c8e704e50256045809512210b6e36a82da965b15fc2bc8d1a90fb2c8c596887c9daf2f74247854516922f3435e8dfd0b9a3b3e02b877c91630c844584ec988f616ea762c59b091e3822761c1e902b6071a403c2d30189110e4038442971f2f742478b8e9c972f5466887e68c27184c317c62f0fc531b66368c089643397459089bf937e3d8246bc38f04310b6e5ed83010dd60b6a101cbd90d7629c446186730406235a6a5cbdb0a4a1b52380c70116832d045eb4c2b97ae0c944ff4bef88da13f24e6cbdd05f62732175c76705d51bfe5f786ff179d20ce17d8c2a82ef20cc0bb4d499a920b7c4864b8997ae0c645c44c358c7e29fc08b4b8588de377a30ec61d1c7e122c28b878d9c36386461a8e4083632f3c3c681b0963f2f742ce8b848a6f2f6c29b8b1e9a6710e46a54d0b8022342a653cca717a9316e6998bd4875f316c1d74a458b862912625cc4b179d057e007815e9b7f36fc5ea4a9790362a5a501ca0317a9336666c8bd28113030c0444099875a085c06680989bf30a9c7254455801e11526e0cdf907a5354e5eb844513fd335600e8019040131b6011801f040130ae2cd83f8971b0e845b0881f171907660b981d90fed16b605285ad12212e6e4f68a6894ef2e6c5e648a794ee2f32451cbdd0b361af23b1c5a10b2631e2034c0690c170c845eb45ad877a0ff20d9c2f302d21732034c069016b1fac5e8406997ae2d8c18b8b31063a0c8c216843b087a25945cf8ad715762b1c5ed8bdd0b362f34053829b138a334c33e863f00d2029c5ee859b03ca31b2034c06700d206cc66a8b010ec614e430588e71b82229c45180b50b5a2fe403f892f0dd60c041d082d9149d182e66a829b014e2b1c5ee8ad515a63b045308bcf036220ec38383eb0be6182c43186b514d22f423b1c0a70b362f6c5cf8b31160230ac29c87f102e608dc03f86eb0ec6180417989a3060229345e880bb084e131a66ac7a70f423b02636c6bd1d0a2d247034c2b943e33543f4467d979a029c6a946638cc619f2101c20318d9158e291803a85d7158c72c42c985920baa273cbdd09d630ac2734aa391da2a8a03dc07b00e608b2749c08500f208b216dc2db151d19be5ed83a101221bac52741418cde2f4209fc1411d2604fc3754c8999122f52452cbd9089202341e5466f8cde2292760c29b1d6f2b841374eb38a521d2a758c5cd047a311a1e7c40b079d3aa60468cac925b0be44964e7b9a9a39ec2464331974a0cc2752cbd908ae01146f94b959952216c3a3489797ae148c44b4b1b96362e5274fc2c71d3b11bc52e4e599c5a2f3c70c88c51cb13a664f883009d1f2f5c1ba8eb09897233c4bd4107820e312a095cbcd0256119c08e479997ba1e641804e8b97b60c0416c85ea9d0f0b1c54a83fc9bfb2f7418086eb1bf908be5e980a7045d371e5ed82dd1b8d213e4278bd0818b))) (q (q (ReplayFast.packedGroup 6 0x29c4e289c685573aac1554e7b9cd23802591cb23160a2c02735c57d17cd391e1638cfb88de330a635c57f1cf520f6190844513e9190e2be864281832f4c04f883d1dda030248fcc6b123d064e0c98cfa9a17174428f448d97b20b742bc848c99f706346df48038272090a32ac17701c6200a04dcbcd0136049432a4c7f93c21124531442598fe10947474c979d662f5a63ac53517ad2e0e1cd84451705314e7448f26941b2f342378a0c86a30b741a844038bbe0e3c2014c2797ba15145c74baf96aa31d42d08ed695fb2f7424886bc95172594163842d14b110964b289e1084a296a539c7831cd62bfa4e7c63f1e2526765e682a119f525667818bdc82c7058c35e8300838b07145e6494982da325a45ecbcd08de108a450c217035521de5e888271de920ce7a1895883530c940d48c528e97115c62846f9872a2282347cbd5018e2bf232bcea31c0233844f745998b32342a172c2e517ad16c66bc876512f914163b3845d95ba386a207c44d1e410dbe16e8323117909ae17d859b08f209aa1b6ce2d184d0d2e3478e0085570ec44a4876481872f3405080650b9a030c32b429586360bb211ecbcd014e00b211bcbd70a46225c3a589e10df103de5eb852301ed017e5e6805f08b9087e5eb836f1d850816563807c823f08f42828b3e81ef2f5c1b782d90695020e02c836c80fb2f7417d848f1e2a01f43758543179a11e402c8083010b0c645eb408386da0dd45eb407d906602145ee859b139e2f543d08bab013e01f407180f7175e1afc545407d840a2f745e682ab1066020c03e859b08d601a47968f2b013e123c5df854305f6273429d8295046e047c207821f00be16c44eb887708720bb46ea891914e60b7c4ce8bd09067273c5ea820508d63cac04f8bdd0a8e20ca4e7c20517ba123c2e389cf19a720bc5eb49cf840a1d3e5ee846b013e150c24789cd05f6289c0d68e6300fa24bc176874f17ad08167958cd3139e29c41024cd39e56027c5ee8bcd08f220cc0418b9f016a334c0718e469e5b027c00c8bdd091e166c17d8eeb0bbe3cb45ee88b51e513cb6419847917993cae04f8bdd0b360bec5ec88b5179a11e462b8f2992b62e7c64544998b82126428f4ecf979a049c76747678ece39244898c371e0d3a2e3628e8a9e4f39a45e88e171a4a3c9644c8e811c0134d65e785351a693c8e022806106893c860228a129e3f39245f284869e3b2f641c78bb69e2b2f742a184e69e2701943f84f05929e3032228c06508a126ee4dd8a8293cb2a544f28a589ad71ad46b54ef797a219cc5b486fc988b132462284c49dc3264c05e8148975b256c5d64487890e39244898c371701309e78d8e3512262b7470d8b80936f2f3c70c88c5184d0ace4db82b28fdf04244a789810f061fba764c109129e260460687ee893f3c6c24f49499ee225224a9cf7112a525f67b8897c99733dbc4a9498b9972262a755ccb91eb52b6656c898a926b3a8449a4d259d42349230ec61d1ced3aa630e8e788917122c73b494f891639e2084c48b02111bfe37f894e9d471bfc4a84d2d8dfe39d23b3c7671a59121e2438d2c8fbb061c3ee4e8d9e262f5a49cccd11271314e2478ef6866b314c19a4d17974a345a45fc78711ba22fc45d4c898f4232225b3cbd3014e2d9a732cf0517a931c61c78c7098a32d846284de79cca2f5a68ac3931a29342e1528ec893733b845e6431b8636342a4cac3951d5108be2d0822e88a71684229427184e22f5246cc0dd064a06b42c04877874e2362136c2ef04d9057e0d0815e8307060c43b47dd96da1d0c3ee496f8afe167a159c981056503ce0798f388fdf21b44dc42b3856626e21e9cad715761fba079c96f132a03cc70d8517091639a473b8aff07a61d9a6e0c7a1051125be0798e1b0a2e122c0848741930239a473b40f381e6122c45640f3821239a473b898112e626547568eab15fe03cc3a08bab1d591d0668b8bd31d023a34751896f17a22f3407f8821089a074455d8bdb1b4e121c6e08e1900920a040c685350e820c745638c2d17ba05ec453893892df2b74456c76712dd229e18383ea8e8322b44f98f15038d074601f81a30646379a079cead17a223043c18eab174a209c6d3848712de370456e8e1905320124140818d179a031c68b86bb10760cc47408bd91d1a115c7518e71104203fc3a082c7014e2834453889103a203cc0e38df318a2057478e83968e83256c35d8ba517a2230452e869b14b21bb43bb8b450e813c7637688449e37121c4b7478397a639fc44c87829e33049404881009d870b6442b43918a6a3b0a133c39104cd3bd65e88673109d222e53a8abe8faf222c3eb4d5b9e9a06d67aa81b484e323041384c8991ce32221efc3a107bd1f5e6ad87d69c87338409c88890ed533ce2ef8c0698e3112477a4c6997a62f34053829b182631a204bc08b012e0e741058cf2919b2f34063829b18090cf6466833c906b2f340638834889f2e942274c5597b20e4c72145d9874a17620dacc551cb901860188061023501ae03581b4806b00d463846999cba0ba434c89669e2f083405a4f159b262f6246cc01500262362317c6110c5d3bae5ee816909ea139249ccae112720bb263bcc771932226a2e5c9710b960d0a5c6cdbd1b7633843988e12846f2f34237811c82ab2e3411b414f87960f440a7815490ef06bc43b4a379f66) (ReplayFast.packedGroup 6 0x2f5c16e89e3165a2b4c56a844f0552125c47b40c395ae2e943ca895b006a2f4c4f18bd915762f6c5968bcd04e20a840bb8bdd17ae115c061853915a6154456a847f089d030e55d8bdb17ba2f645eb82dd006a278c5d28bd3165a09c422b88271182030c3378c3281872f341508abb17b605dc7674065818601921f7cb49176d0fa65e68ce307d20fbc35e8b49084511fe5a48ecf1e3909c64138ba50f1e09c436783ea88d32d247678bb68897266c4e48d0118322e6a1afc7ed175907ce0228375068901965eb8bcd00ca2f742a78375008a2ff40938081068a17bc22581f30a6205b423f846906be34725bbcfa71bb635b24dac9b516ed26ce5f189b2984b2acc6124c539e722b62622c99b1f4e33b451d8c2593623434601c9af17c60d0c4d9d02713652e6e4d88be316ef26bc81389711367252c4b5479b9f761e6a49fc93f13652c7e64e89b2962f3eb47e0499b9f56266a51dcfab1f8104260848982946f04244c049afa0ae26ba4b6d05712d925ae82b896a858729641618a5a940b3c0c5ec416382c62f7212ac5ef04a9263e4c78bdc93ab2f6c27a8c4501622c5a3eec487181516ee0d787dc8a8315042dd4391831a0e42417ceed17b11ad635a8b9a8f27123c41742538b66094a35bc6b70f250e661cc8a04934b27646b546ff988a2f6a18dcc8917a90c564b786fe84cf0c54133400d801a0c6a4b7c7671a590e361c68bd692672f645ed853505ba2b5c527439d873a2dda274cbdd17b613a44b78c4487b715141ed48f7979a029c451823e81932f742a78dd880f32f340648bd9024a0244601807917e9127e24f8e48919323dc7c9480f8ca226621a8c53506a11d8e27d877c892b082424a8c5e8b33314c2a4cb8d0ec100d656b80348a432f5c16e8e10894f2f4c5e68ecf014e203a12ac267052907964d28cbd135100d655d803480ff01740cf40358d762e944ea8b1f0532209c5ed817703ca01fc01a8bd90ec6256c5638bdd1dae32546e182a904a909ee2a4859884a714842be845b1dcd08164998bd680ff209c1018035963e2f340538ba517b627540f28205104e05dc5638bdd094e22dc45185450b3605c43008b4914ea325451b80350f2a28447a38c6f175a2324570403597b613c40bb8bcd0a8a16645d281a5179e09ec5e685450b32166c053829902ee069412982690b6600d403f8e8484f7256c61284671d3e27845eb8c2b14762b8413d8be6984b166c5e6829917b629dc11e8e09072a24e203fc07f047637945f9c467151116ee2ca85ba8f271e4c659412388f201940914b1f974a2f4c35d88c30f2d2b363d58d1487b7148c45842d397b2031416983cd07b60f8c6014a378a462f5a01acbcf060227dc01a4a2d979a0274099811c85532f34154829291930b1c464498f86020bcc4c749d5904e1e8473249c79e722c921a5c34b169d24ce2e8841e91ef1f5c0da48bd97b61494762484b88ea177a418c8211811203e2fa8bf288a311445e647a99f3e1ea2404c46b062e377a3d4c9d50e7e3eaa3b2cf9f1336265c7d5840d1f120aaa39fccb90eca254a01ac03514551cbe3978a370e7d1cd66de87351b751d4e4998e0c8c571e84315402f858e00bc02e8c248e7f20244074655863a012429a82d10d2d11d64188bd683cb2b1c0f2424d92ca107a11fcbcd019222f20f2c85117ba08fc5e6824d15762f6c23a8ba10f2a209c46089c70b36015c0f28f48892f2f6c5ee8b491e8a242223acbd712b6209c12688c115762f6c32a879510a22f3405382a9047e2f742cd817111ee2e8416e88a9092e2b545698b1b192628b43c487530be61a6c3348e471122293c69486ea83cb079456b8b48849b08fc23a8bd702162e8441389eb13da1ea46df8c8d179e064c5e6885117ba166c0b88c6f07d60934182825d10962b8223ac10b1742209c3d08dbf191a2f7411f88510b362f34053895b1c8e315c17c817102ee31bc53b8ae0847f2f6411f8bdd17ae2f3419887951742214441388c1138e017455d8bdb11ee34bc56a8ad30e7e120423a47538f2a30b4653448195c2287a11fc23f02150b8e1718477163e12043a9423f90a22f3405382a917b22f744138ad71146316c5f9820311860cc477180c9047e22f24c6cbdd092a3bc23cbc7a10f2d214654b8bd28e7f2d845d08827185a28445698ad50f2a230c4c68ee310a21cfc1f586fb159a1f8a653cad507d61bec6594c5b985a2b4c56a8bd918b62f5c55d8bdb179e06345ec8d93104e31941014c5b9186209c62d8ca70e7e214477141b59e8606d21c8c28100920e427a4c38f08de380a787cd2f1e1d3d1e3f68c8c9e8b2c6c2a84f3f817616aa47bc8270fda23da0c1ce9703063a52011c02300420b9279ec197035e133277ecf39055521364268960879f253c7848efc82270f3c0894f3b81b62fe279bcbd70092115c16e841f189e320a79aca830e8d279636789e49e6713d46044f318c8e3c9a797c6991f253c7e71a8f1e98a73a046294f2d97ae0c5c1ba840e9e5719a46504f21926a22646d449359c1624d2789ce5d12a53c0e6a682da9d67256c7594dd99bb21e62502c31d140924d67408e891cf624d2776c2dd0af23532636cbd7062e3a3240bcf39102d0aae7a082aa902f31b459088171c0131b679c8bd71eaa2c8472e8c6d1c01314e7058c529d87382c3234eb3974a322a4e3cbcd08de)) (q (ReplayFast.packedGroup 6 0x145c734848b1e721e0c4368ad90ca20502038c10b006a2f545eb8bd9052a115c0d181a10df22c745638bdd1a662294046857b0afa2fd409f827517ba03546188071048e2d2429f854d03ba1c4213ac4050afa2f745ea80d512520f841f186a504ea10ec143427597aa09d413f8ab8848f101c11f413f834606845ec86f9011a2fd45ee8457163a035423683dd16ca24a427a813f048e3a9467e429585ba042a05dc0bb0bf90a1e37584b51aa1050670c85171cd2122c3c1886d17a6207c7a68f39179e369c2438e7310163bf47a08c451eaa3e4c72e88cf0282185c62584cc84e32f5c5ec8457114a108a117c81f17b22e7c01a8bd513c62a545bd8e0f18fe282423440f9932e03e2109cfa7161607ce4a08d011735076e1a18d0d1365075e4b5834283ab15f454441938aee3b9a0b5cbe3204e252c4cc8ce719da402449f9017147d00be5cb802e8287050c0404165862a385a096c78b1151048e816894a823720043fe40fb83e62f5a04cc9bb152502262268bf9087d0036563800c805f29bc46888f8801b2f5c017803517aa00345ee854f179a0a8406384790246114417d84d50146172414a84af0bde0b243a9402f97ae03ec01a8bd503ae170c4ad85c5179a031c61d802f0112137450f8bdd1596026435c87d0813300d45ea81d70b86256c2e28bcd018e30ec0178cc301132f4c2c98bcd02d60b1c54a8a770b920592017c03517aa2f3415080c703ae170c2e280fb0d822f3c04485e511aa00bc5658ac9013227643e887910259026601a80fb03ae17145ea85c3005e256c5648192805f00d45ea8bcd0542031c04485e511aa28cc76781d70b8616bc2db8c3b0b8a03ec3608bcf17ba163408d8bdb09222bf45b089d70ada158440f8287167a00bc07d803517aa075c4eb85c30b8a0d8a017c09902ba213c6e985d70742221465681d5058e291c0b186eb060200bc55e86a516920bb41f0853f00ba16ac38841d592b6299c5e784dd14c629bc43e8ad515a60fac0ea879103b61f6c4d189a7042633da04ccbdd0b1a2f6c57e8491179a0a840638ecf0b5e16dc22a86ff0dd613d404c80c4823700d45ea8bcd03ae17042e286c102362f3a044c035179a1b045e788cf006a2f343608bd503ae069c5e785c5187616dc2d785c312b608bc0448acb0542031c07d82a90fa204b61388a4b02590aa601a8bcd0d822f540eb8bcf0b8a30ec2db85af0b86256c11780891592064c07d412d979a185c27f82f50c7e04b2138c95b0d7213720c9c9c317d6128a044cbdb0342068c2e481a7179a0a840638ecf17ba1634248819315fa022405183010dd62d24352853f03ba1544388861f163615d41ec8f3f099108be01a8bcd0d822f3c77b80fa83af2b1c01a8bd5179a0a8411783ab0ae20eb40eb422f821600d45ea8bcd018e0a845ee858d020e03ec5b0849115fa08bc5ee858d15fa12445e68bd50542041c0638ecf0346044c60f87ab0112028c47a8583060204ac0b3888a845f28cc2f2827711aa0a1410a82170aca031427a8abd05da0c1455d83eb1ba6057437f8bd683af307c13b40c59d9e2f745e68959060203145238bf31579044e5ee8bcd05f22af408984f518f9064e5ee8bcd0542031c60f82f9157a044c3b1415f99d61cfa0a3c5b119d503ee56380fb006a2f545e680c70b822a842b2856f0ad2085c15085db17b22f742a28abb17b63b3c57e8b490b9a201c62a40fb806a2f343608bcf01f62f6c5cf811b8f160a22089c1d703ba1382083c47b156d03ee56380fa81fb2c2458d814681f72f6401a8bcd17aa03ec61d85b70b5e26545eb8bd907262f3415080c71d9e2f742c684910af2115c246882f02260fbc20486eb02be14fc6238abd018903ee5eb8bdd09222f642bc803517aa2f3415080c708ae0b74619858d1d9e0e4c048808d0dd612341f78abd0812101429f854d183e2afc34740f999da3092032cb6f1e2100d603285470069030e5ed85351d1501e67c98b5c80cb2b1c01a8a9517b2278c6208827174a01945e78abb17b6256c03c801d0086230c35d8eb3032629945eb841f0dda0b7429a89f1126610d425d80fa80f32f744ad8035152a209c4f18ba500ca2f3c5ec8abb17b61aec4618eb314ca2f5c20f86ed085a10d449980790dd50196563827117ae2f74032854515762f6c01a8ad70a4622c405ec6d1152a256c03bc69b07d5019656b80c30f2a2f3413882a115762f6c0bb8bdd17b22f5c16e8457104e2e944608077180a02f45ee854f05e2006c03240bd8b36032203bcbdd018605c43ca827117ae209c01a89e3174a230455d8bdb152a256c15480bd0afe167c23f8ad315aa324c50884bf17ae2f340e88bd9073a2e945ed8a0917ba05c40bb82dd08ae03f41508bdb17ae0b740d08263183e169c5fc822f00ee00ec07c80bb1bd103f607e8127023503f65eb81d117b20e745ee817105422f6c16e84570cde0d7c104892502c201dc25d830109ca041c21a80fc86bf2f645eb82ed073218041af40bd974a1e545ee80c3179a09c41508abb17b605dc41388c108fe02f4274c539115112fe29c84bf096a1544274447f92b62e9401a842993ca1b441f540bd979a2f6c5ec8bd705ba242427980bd0b9a115c08d8bd90cde17ac1e584291b85046e02b803b085a046a211cbf9028d0aa65d2879512b600d40618abb17b609c40bb8bdd17b2) (ReplayFast.packedGroup 6 0x41e006803517aa016c707803f05322f3c4518bdd179a029c02e8ecf02e2166c5b086eb157a041c5cf8c79179e216c3398d58820f08ac2538ae10f020c14083411390b601ea083c66d07d503163398780807f2f5c01a8ead1c32145c006803f173e016c4eb8bd31b4e121c3f7894f0f0621b46298bcd157634145ea8e0f12b63f1c5e78f39018a03ee7238a46818b00d45ea8bcd054240140068bd3103e2d845ee862120263ab45d7902d01f5016e5ee805b0b3605c453a803517aa0a645ec8e0f179a029c0958bd708ae0a54062809108160f246e1849b047630cc23d8e6a818b2f3c5ec8bd7052a00d45ea805b05322e7c7078bcd014e04ac7678abb17ba166c0b88a751146256c18086eb169215343c581e3092e04a4321405d8d7e207c325405b97ae016c5ec8f8b17ba1884809800d007e2e7c7e38bcf006a3ab40798457052a017469d89e313da27ac58e8f9f0f222d141f58305027e40b4286851b1a6231345a485631d4a1bac046898d05d901767c580f3006a3ab470c85171cd2122c3c1886d18a619445e9805b17b2103401f895b1e9a2f743109013173e3f1c5e78bd51c1e2aec8028bcd1b4e1f744058efd133233b44d8805d1f26391c79c8a471e823d5472e8e130cbe20ec1f5405d806a2f545e682a117b210344ad8bdd0c42404c0068b9f1f8e2c2c6868be3204e25b41a1896b129625348168b4d0a1a40246738fa71f3e0fa4117405b80b600d45ea805d0d7e207c53c827680bb016c02e8bd90189017602e8bd6818b00d45ea829904ee0824707811304e60a145ee859b02e229d404388a305322f340538107025603143bc811f157d03068049027169a25b44a6896b0b9501765e98bd9081a3e2c7a68bdd0c42404c006803f173e3f1c70c8517179e00d47568bd501e6115c734848b0f0621b4629865100ba2ea47cf8997018234ec4f689eb163a1e4455d83eb200a33b44d88f39027e186c816854516920b941d88ab31a1a2f8c813896d0b9625ac4a68b4d2012339c7d38f931cba3d547a080f1901639cc3b340c19f16003407980351d5a145c734848b0f0621b4629865117b210345e98ba91f3e265c22b8bdd0c42404c7e38bd51606383c55d86bd200a33b45e68da705421f74767880b1dfa2acc6868be3136a40b40d48dfd163a291c37c83e71291017602d8bd9052a115c6288b5f0afe00d45ea8e0f17b202440468bdd17aa2f34150868f04ee3b3c07886eb0efa131402e809305da1be41698abc80f701ec74980c0828340b44da403f807e2f5a03cc2a11d9d00fe03c805b179e091c01a800d158e2f7469781db007e1afc50f8bcc807f2b1c01a8bd501aa01a40a0803f12162eca0edcccf103e076c63c4141806a2f545ee82991a5e050457082ed182e27e446a88de83b72f5414c8b6110b635641d0866d125e076c1f5424797a601e45638bdd103e333c01a8bd507b62aec06a8bcf0f1622a458d8247179a0a84149424793ae2f3c33988cf084e293a07dcf4d0c362f4c40f8b611cd22cf47398e13101635e47a0876501f501e6563844d17b2072403c81dd88d60c5c0ee4079979e016c5638ccf17ba00d45ea83db00f201a40b1c95b1662058c58d878b1601058e5ec808717ba166c22681c91a5e0dbc6a88ae102c60bb203cc03517aa2b1c5ee83db15aa2b4c6678bcf17a6207c4ad8079047f27b45288a4d168a17cc3c88613166222a46eb863b0fc6269c3e387cb05763cd203ccf4d006a3ab470c85171cd2122c3c1886d1e72186c4ad8f8b001a03cc629865117a6207c5ec840d089a07245ea8ac717ba0f6c8168621157640148098ccf179e01e45ec838f179e0a5401a8bd5158e2f741ed8ccf1576113402d857f194a1024202878b11523ba458d80fd1a1209c421d80931dce0a4413b40799752220c7cf8b7516e2265c3c588a916462c3403c8f631bb627047098a9f1376188c2ee88e11c5e1e0203cc9b7076201e20efc2f301d507765ee82fb0a9e2d2470684f304d901e65598e731a02202c4d88f41135e3d541a18e5d00f225aa0edc30515c20bb460b89f911aa05745ca41c997b20e3c58e41a7812e0c020d2ca9f112a13320aac6b91e01050e37b834a82272f5413f841880b7042c02d8bd7006a2f545e78b9f13ae2b1c5ee81430b36256c0d28113183e0c1c0d34143806a016c5e98143173e275c56a8bd502aa307c1838961034f2fac1f541a5834630c46978141183d05565638bdd13ae2d8440f8b03006a2f54089c6bd1862383c0894143958e2f5c4eb803517aa30c45ee8b61103e2c0c35e8d2f183e2f340518bcd047e11bc5a481dd0c3d0506052892f0b3605c45708155045503ee6768f55136239744d787a903b501c65448a4e80b7042c01a8bd5034a06845eb8bd900e22b1c8098bdd001a2e7c7e3829508ae068c37c8f8b01e640b40d38ead163a18840a08307010e02341f58bd30c821d2c1e5881f080e10242028ba91f3e04fc2a782fb16920c042d28ea501f6016c25a84eb0bee16540e481430a5905060068bcf006a2f540d281a117ae2f640388ac715762b545ee862108ae068c37c9013173e3f1c14a8f8b01e640b461881a71d5a307c12a8ba312ca05044f18b450be63e7c09f859b02e2077c5754141963a2f745cf8bd9006a2f547078ecf0dd62af42d0859b17a6207c5048497176d04fe55d90051c32))))) (q (q (q (ReplayFast.packedGroup 6 0xb6016811d0bbe0f641768def1bfe3b94097813103a90cae4ad8b3118ae30d430089a31122381c08e4249803e006c5ee8167184d08de5eb8c0903c739744e3414d919e1dcc33489e6813b2e7c5ee8bd9179a0274099c13317a1027604e8bd0826709ac42840f797b614d436a409d97ba2aec5ed8621200a2f5c5ec8bd5013a40b47568bcd04d62f4c7c59013115a256c56b80af01f22f3c70d85350daa1d9c734894f14e61fbc739886d1016262c32881331f8e03da099c2dd08f20bec222838f062e039c08185df0dd6343a07ccad515ae2f5c5ec895b16620b7440f847905f620ec3c583eb0be622a459186690d6a2c341248ef9156a16845818a0916b20bc466180fd1011027604e8bd081ef3bf407c409d97ba2f645e6826b17a6207c5eb8bd506322aec5ed82dd0a46256c04e8bdb091e2f5c29182dd04d62f4c40f831908f2233c41d8ad315aa0fac36d86690492293c11b814d09ea0d742d281331a4102765e78f0b15a62b5457d86db06563bcc3028e570bbe2e2407b8459060202740f1432b97b6123c29182dd1a6211e417d80331e163bcc2ef83d906562a346f78dff013a15fc5818c56862711cc1f7413d930e03c209dcbdd05e636f46dd813b027a13e435283130b0e0e0c5fb405d9e9a01721aac1e906aa248224dcbd314ee12062408bd288ff2f8c20ece0501810fce5e98e7f1132107214bcbcd0a5e2a3c1f98135052e0274097811c87932e843cb4155973e0552149cda7052638b470d8bcf1b2211fc39a83c880bf017c5e64497813a1e6224acae9151d121e397884111c21fe223fce1b1b4e36447168293040a3aba239cf9f081a2aca109c997042511a62cd80e1182605ba22ac0a70b363a120a7ce811b22386c3b38e731d122f4c5e78e170562053c3b081851005114607d8c0a8897397c49c42059b4e2f3466a8204888f0bcc5da8d3f18ad0d8e6c8836287df381468683ee88470d7c1f543ef9d4e0f721b1c16506c63cc21f4cbcd08e62f7417d859b048e029c775840287cf2f647c583b107c10f8e59e84cc87c32f74809862101f10f765ee90130c4226c406040e397aa038c6d543d9872a16421e4cb4f0ea2134a141c447050614ca0b2cf31118a1d4470d816482d73e4c0b543af97a61a0c4408cd882d70d446868f9f081a05aa1d6cf9f081a12b21ccc195075d0d8e6de8dbb19c21cc44f7435f8cd2182208ccbcd01420254016811886a31034585434b8b4221ca19cc13901850c562a48e5c829f121c7398d911d12385c6928183029d05ae7d3816a80bf037402f42f5891628da073c37501cd0bc634f89a111c22daa0f9cf9f1f261ea40f942d388e60bec07642c981c22e0a154c2a7139d0a4e7168bcf1c363c1c14940e7808e0d42072c0e501ce08ea149ce011786076a148c6bb174a28c2143c1b51f250a16598878b18ed09d60538c3504e321ac432860283e73e9c0f9415592b62a54695815507d509564ad8b9f14e2275c19c4247979a0a6c070867c820f404c80289cb162e112c7cf888f020d08be7a6822e847734bc49c422f836a39745c687d6840b04e43eb40c197b6401431080c083b736440ed8e0083c70e5c74f892283bf0e3c2e3883c83b72b0c7518657032e1daa0a7c76b1d45051e31d86b681fb2f642228437087603f2083c999020d047e31a8c58820f34044a0810681f722b428240f19f162f64629814e8137077c180403596f603c2006c00d021500867548c0c801b2b1c4ad8b9f006a2f5404d89d71c1e2f3407d800d006a2f540108ad711460a64767811e813700d45ea8021001a2f7424a829917b2166c043841f028e078c04f840b03b6383c014809a83c7003456b88a317b2051c5eb8021006a2f541c88bdd092a021c102895b05320c040578ece83b70bb437c8cba828f051c794414f9dfa194407c4147958e00345ee803517aa0a640108281031a305c105820917ae3c3c5e640f193a22d52006cac7001a2f4c40f803517aa00845cf895b01e22aec4eb8c7917b62f3456b8e0f0b420a8476780fb0d7a2f5408fc30107222f5a078c10b17b203c4010841e81e32b1c078411384822fe2078c10b17ae2f4c0788b6117ba2e7c4b2881f006a2f54010839113ae2f3456b8e0f16060a8435e8ecf060203ea078cad7021603c45eb40f99f3e103407c40f197ba18847c58bd90226146c8169013173e2594006803517aa0084140818d1d5a0124079853505ba03c45ec82dd004214d45ee81130a362e7c55d811e81e3386c1208a2b03d6145c73481ef09161e0c4368c530ca203c409fcbd908ae16f42198bf9011a053c67e40f19f8e2aec8028c8b1f3e10344cb8ced136226bc1a1896b1296409c5f18d0d15663bf4078411f97b200845e9881f006a2f545e680c705423b3c3c5883b119e22a41f5866f0f9219a43a58844822700d40108bc71799041e8098bdd17b640143108b9a80f32f64048840b07a1008656b802080bb308c0a3405b86de2f5a010c10b158e008201fc375110d008601a8bd517ba00fc46d854f17a62d2440f802116c2275c58186bd00b9008601f8bd717b22f742a78b49006a2f5402d802100b9016e5ee854f16920bec2d280eb00b501765e680c70b9a267202dc03517aa383c03c8bcc807f00345cf805b17ba00d45ea803f05322f3c5e680a700ba31e42cd817116c2041c33981130f01) (q (ReplayFast.packedGroup 6 0x1dc2378bd9081a3e7c7c588ad17ba2f5c734848b0f0639fc084886d130e02746298651132e02542d08bdb0c424014016902d1e9a2f34809838f0206036406ecbd717b614d45ec82dd15ae2b5441d85f307d62824183804081b3386c3b38e7310163bf42398d0115ae26c407b89af05ca036204ac8ad1cfe04240168bcd1cd2122c3c1886d130e02542378bd917ba2f5c5ed853505ba2f341c7810301ba03c656b86ca81bb2f345ec8bdd071e2ed4100809d005a10347cf8f8b1b2222b4734848b0f0639fc084886d130e314c328899717b61884802902d1e9a404c7a482e50272369c24f8e7310163bf42398d01136226bc06cc34312d6252c8138be3075a02ee7c981e2812b3e2c04e8d91115a2f645ee8bd71cd2122c3c1886d18a619445ed8621200a40b47a690131f8e03c41f0880b1e7239cc30d80fb1b4e0ec40f88b8d093d01de7c58d91115a122c3c188991cfe04244368987013a314c3288bdd0c4240b47a6901317ae3f1c078880b1e7239cc30d80fb07ce07c45c68da7093d01c68028bdb005a2f34038846f17b210347cf8f8b115a26dc3f7809d129e29cc4368c530ca2265c7a6802d179e3ce430d878b119e2f5c5ed82dd17ba1884802881f166240b45e69013071e040c4ad8ad716022b4c56a85391cd239cc4058f411eaa20ec36d85f307d619a433d8893149e13343758e5d1aa210ec0f940719f16364445689b70fde02744a78a7310da314c3288f4d1e72186c70c8bdd0c4240b48098bd71f8e03c41f38da710162e344b7404194023a32016c09d179a2f645ee8bd7005a010454b802c80832f4c2cd80a70536010455d8bd70a522f6c16e8f0b1a622f4c053829b1be233bc2cd86bb12b6111c0388d3f1d3e11646158ae105da02542d18301008e30fa020cbcf10760104413814c80832f6c291848f00fe2f5c0ef883b17a6029c2cd895b088e0104163807680ff2f4c0b488ab017608b2020cbd30b36029c62b8d31053637c4677832b1bee2d9c116839504c609a426f8d0a805b2f5c5ec8bdd1a622f340168bd3014e0a6c6f88cef0b3622b455d8e6909162f6c2478621200a3ab40ef8fc7081a3e2c7cf901301b22f345ec8bdd005a2f4c2cd80a717ae077c04e895b088e2cc474088ad157639a42458bdb0c4240147568fc71a623d342068f8b1f3e404c6d3804117ae2f6c16e8bd30b36029c4ad84471a620a6c6f88cef107601c408e40419c36053c3b3807f15fe0acc69f886d1316010477e8651090211cc4cb82931a1a34040da8be31362107206ccbcf1c3226dc4628aff1ce60acc79c886d18a619444cb8ced1362369c09d8e2d02e21514240827b093623640d484670b662b9a038cbdb091e352c5e980a7053637c42cd8c57047a0cac45e822d0df2135c61583b3151d00b655d8bd917ba2f6c247802d179e066c70d8bcd025e0a6c053859b103e2f5c734852305ba3ab46988b3112b6111c6d3807f08ce11ec69f804115c224e473389fd1a3203642d983a10be2235413e807080832f645ee8bdb091e352c2cd8bcd17ae2364679804080ff369c5ec8bdd17b6123c6a58bcd0536029c2cd8bd70a4634c462b8601023201068098bdd17b618848028bd7179a2f640ef8fc7081a3e7c7c58d91115a122c3b382b3013a2bfc4368c530ca2265c67689b11ce6123c6a58f4d11b20c9406e8041033e01fc1808df51c5a338478381651dfa11cc6868be3018238140da87d715861d5464b402da0262f7455d8bdb0c4240145eb8bcd17b2077c7e3840d1f3e3e2c6c888ad1cd2122c756802d136e0acc04e8aff10da314c328899719da26c47398e19118a04bc2cd848f1e9a3ce46d3861b027638b41248c9509ee1c0c7218c090ec20ec479884731e8234347aa8be31cba107209dd00517ae2f345ec81df1f8e02747a68f8b1f3e404c5ee8d911e0e3cc477e8f4108e63d54686822f08fd00b65eb8bcd17b2077c41d812f0536207c5ee8abb17b6123c29182dd1a62256c016411995c224e406c83950b5a0462097c899103e22b45eb8bdd17b22f3455d8e6905ea122c5ed848f0a460b7431090051d5a077c7e3809d1e9a10347c58f9f20261e0c436898718a619444cb8ced136204bc8098bdd15762f6c310900517ae2f345ec81df1f8e10347cf8f8b1b2222b4734848b0f060bd4756886d130e02746298651132e33b44d88e7f1e9a04ec5eb8bcd17b2077c41d881f17ba2aec7348bdb091e148c16e8ead1a622cc44ad878b1e72369c0168d91115a122c3c1886d013a3d3430d8bd917ba2f6c2478d4b200a2f5c5e681df1f8e10347cf8f8b05ea261c6298651132e33b473f9013054e0a8465f84511c86302440582eb07623d045908312827738644db8e7310163bf42398d0d17c63ce46d380c11e8238147aa8315102d04be5e78e1b0336352c3b38e7310163bf42398d0d12b62f8c0608e05036a2d3c11b887f025e391c69f89eb13da1f841f586b90c7613fc72b8e9f02631bbc3748c3f08b20ab4635891e825f364473f8ac31c023c1c71682a117ba2f6c2478d4b17ae0b742a08da71d46338409c80c30602177c2be813a805b00b44ad8bdb19de0c246ff8d430be615fc5048a9b07d619a435a84530f0100b6016811d9c8e27b41f5402d97b6123c6a5881f17ae148c16e8d31005a2f6c5eb81df1856116468f402d8a8200b405486b507d5) (ReplayFast.packedGroup 6 0x2cc44ad8bd7088a0b74193889701b20d5c038410796462054083411d903e21fc2314033973e00ca08dc1ab0f2500d65b0881f006900ce019802101cf2b544e88ad301cd045e6a4891a821b0c8c6a941078bfe220a076c82d0d6a283c62e40e794e22a544ad80418db62992019c0211e522b5c5eb8abb17b601045e7853517b22f745e68bd50066008404ec6d501062f5c5ed853517b20b745e88bd501c2111404e80e592b6278c54a8ad515a61b6c5328a7b16622f6c5ec890d12023a3458789750afe039c2bf895b166225d458789e3152a299453d87a501ca1f82073ce5707d603966d686b50cd2198c5048a1d06062dcc5b789ad195e0ab206bcce10671027618e832308761082041c535088a0c5c2498de701ce069c041404195ae00cc55d809d17a2008456a8ad30f162cc45eb8bd917b60b7422289e312b620ec36d83eb1b5a198c183866901b222a429c80d717b22f6c16e87cd0afe010206bc06919fe240462580d681b31e2c4678bd705ba1114190852315ea225c67f85bb01af25d4647409d97b22aec0198bd507d22f6a041c9ff127101c6569878b10760fac6d686b5015227141ae8897120213a201bcad30f1620ec45483eb1b5a19a43e6403395762f4c5988bd1103e0084016cb7b17ae2f645ed82dd088a2f744f1895b073e282456b8ad307d62e4441d8bcf18da00b423a876e805b207c5bd8bdb17b2278c5048e8d086a2812014c29b00be01c2010c02904aa2e7c0108bcf005a2f44467878b00522d84538883b11520fac1af87c71ba500865cf8abb17a200844618029104e1e8401b8b610066275c56a84a1185a22ec4768b8b10ee0b8c7714021823a2f547568bcd1cd20084019cbd1005a020c014402197ae2f7401b809d01f638b4010886d17a60a6c0538df100663d347408e731d122aec5e88e1b1e0e0ac461188ad1d92314c02e846f17b603942cd853500522d843398621200a00b48168f9f202629c42138ad7048e0a4c3658f431ab605bc20a8f89122e265c0f9869d086e0542041c83b01b20faa019c03305a500de5e88a97173e00b45e8881f00522d84339811d16aa2b7c01b815d1942097c46588d310a6215442c8ad515a62cc4538895b0db6388420883eb0fc2333416a863b0ff900de0768e1b1b22045c7168f0717ba2f5c55d8bdb0a6a00b41e9802917a22d8440f811d16062b5c75688ad0ece253c7348aff10da39cc1598bcd08de226418d8d2f0ce61884802902d1f3e404c53884271b4e1b2c06b8037071e10d41d384371f12245c15f8cd1056e191c70b898b0ca204bc7a68efd02762c64670813c806f2aec5eb8bdb0a6a131c48a802d0052035c5ee86cb1b4e386c6c88f0717a22d8440f8b031d5a22b43b3894f1cd22bfc4368e7305660c6c5e680e108de226469786730c4240b401b846f17ba0bec18b8de1021a020c3cc40379e9a314c01b846f17b611141df8e030afa04dc08d8ae90b7a2fba01bcf89122e0afc3288337056e0b941808647061a04e40238247040a385c6a383f3036a3bf446a8f95006e241c0838cd104b2028c090413d9192084a09dc301006e0c346b9412f85f639842d280830601045e0148abb17a22d845ee881f01da0c6c5e680e108de2f5c5ed85350ce60a840c68355022e2b545698a710db628b41b2411d93ae00a208dc46f17b614d469784450daa040c16e87df0602245402383bf07b204dc66881fb1a69045e1e98e9881db00b45e8881f00522d84339878b0f9a22a206cc8cf0f1629c445487cf06bd02765e9829b014e37c42cd846f143e063c0ba407188de2f4c053829b1be203b2016c0b50052092c016802917ba2f4453889d715822f5c19085c715762f6c1a78ad515a634bc72086db033606ac6b78bcf060e08c2016c02d179a2f5c01481df049500b65ea8ba10d7605145e84029973e2f443f5809d179a2f645ee8bd7005a2cc40388abb17b605dc16e895b179218ac56b8bd315aa30b429c859b014e0a6c03f8df100520b1c7238d3f1d3e17cc22c81470c7603646eb4071813a2cc45e68bd917ba2f5c0388bd30b36029c14d8abb17b60b7408b82c712b62b5c5698ad51c8e34fc36d89ed0be63a7c08ccb91107618ec6eb845900fe036208bcbdd17ae2f645e6809d005a01c455d8bdb0c4240145e980a7053637c42cd8ead166240b47a68f8b202636444568c5700ee180417c8bcf1c3226dc67788c50f16253c7828ec912b630d479c8a3710da2c044d18c530c3614e4328811917ae2f6416e8445022d04667e3813d07ce369c2cc40299bee2c441cb86f908b200a4012890c81b32f3c4d3884b180d01c6756802d013a2f345ee881f157601c406c8bcf0232256c41d811c823300b45ee8bcd013a207c03880d9179e1e2c0538b3102322f74038859b17b22f340538c570c020274016881f01b22f3c3c58bd717b60b74598844501c2256c61a8b01134614e408b411992b620ec4548ad315aa02bc59185f307d62c3436d8c3519860b0c35a8a9b10c621a408d860c822f233c034883b148633fc21140d9966201dc163895b15a62b5472386db13da17cc5a28e9f012b1f8431d84ff0c5e375c4d386ef0dd20aec6a3407797ae2f6c29a829b014e166c5ec8c5705f2256c56b8ad315aa02bc11e81170db638241ca83971272116401489fe80e340145ed8899103e00b45e680711cd2))) (q (q (ReplayFast.packedGroup 6 0x1141ba8059024e0204329844282d70c7c0b5422f9c3238b47008f0683672f74375848f171e06cc273420184022f32116cf8905562c947c48bd9156628ec5bb86d68427335c3cc4205824e049416d409b91c6026a101cbdd091e11e417d85431ba2125c62b417797ba150c43041379e2605dc09b4201990a0aa463041ff91c218a20f9cf9f081a34e20f1cd6d02ee063a0edc36d1c5a2f3c70c88c5170233920ebcc5107be1fea0eac4570122102c62889db16a906de22b8f6105ca0cec78c41b583061dd20a1ca7d1e9a3804790861b1dfa0ec4418877482773d34611813a804705ec6b680231e7a050a0a8c1511d5106ae7618f2683532f541cc8bde834f3e7c206813b06ee04f2010cac70041017e14d805e82773d3409d89c6833f170c6978acc831f20cc797414797c62c7c0a3417b9e9a0a1a0a3c1470246075a0bbc0231e7a3bba0bacb15024640940a2402180422f320a6cd171d5905160a2814d12e105ae1d5892c82cb11cc686415f97a611a45e6415186da3c6c78f4123a04e048a0a7cf431d5505368168d70828f40b44d74145a05a25a209ecd79132d04ee4be89968273382c43d41378d32254a09ac6991f2904be4cf82f0821b0f745ed410993aa2f72083c8e719e901de5ce807681f704345eb405d8b6a0a0a017cb0d005d00de32a8bd6806721b41598c5280432aec5ed805d17a600dc019802101532f7478b8d1480bb00845eb805d006600dc18d82c91e522f4440f8bd7004200cc01b805d06362f7417b858d08f20bec62b80a901f31ad455d8bdb159a038618283ea80bb2f4402e8f2917ba00cc0108bd71576035c01b808381c2085c10a808281c334545ed40d7973e280a02ecbd1004200cc1c9803717ba2f5c061858d00ba032614a8abb17b615e42488d15042e08540648d31114217446e385230f5612644c988d909a2327a064c83b119e2e7c7748b4707d60574795408381c204ba02ec02117a200dc0838ead17ba1634061889900662e7c1c98f4d202636444568bd7179e386c3b380af15762f6c802857905ba18842488de31a2a14d473486c5151e035c73f87ef042e085466583cf1316308c02e8da70ec2076c5a78f431ab60324698819b010617443d58cef09a2160464f40c99f8e40b412a8f8b026d02be0708b85063a0c8c566810a80ef2cbc4794037804239bc2b3856b0ada15842e2803317ba2f5c01b8bd115762f6c4ea82dd00ee170c794895b04d6326c12a80af0bbe2f4c56980f915aa2d445e786db0a6a109203bcbd1004217145ea86bb028900de01080371e52170c05a4037806e2f440108e6f0ace15ac2b685610b8a00cc5ee8bd7014e1fac4ad8abb0b860a6c0578bdb16a2095416e8cf91c8e3a1c448810300ee04e4770403797a20084737856d0ac217140198bd717a6280c2e18abb17b62b4c56a8b4716a20b7436d847103fe0e8409d80211cde2f445e985c51406170c12a8f8b1e522a5c7568e7f1b2222b444c81091e7225cc5eb8bdd006615842b585af0b6e2aec4ad80af15aa2b4c5a88e470ada040c5ed86db08e211642468405006e2f6c16e8135052e04e44c9403781f6253c539886d18a619447a6861b1c5a369c3108b47200a3f1c816901301ae39a401b82eb0aba03245a781b5026d04ee5e788cf1dd2185209ccbcf0a7204b209bc15f02d504be5fc8b8481db06dc20140e38c2218b427f407197b220ec3e882ff05723302019c021006617145ec8bd100e2280c07640c99cd2386c3b38e73179e0d8c5e840c397aa206c46186bb10b9020e0cd8d0a80672f740718bd7004201c45e8810717aa2e7c5ec89d712b6391c3398b6114e2245c0418571066e08542b78565042e2b04019881f1662030c37e88cf11be1e2c5ed87e515b5030e5eb8bcf16fe03245eb8255157602bc5fc8d33018606642c040c9833614a4685408381c600840388bd1020e2e7c5ec89d712b6391c3398b6114e2245c5ee858d0066207c09b82fb1cc204bc37e80830a162f6c18680c8826f2f644eb8bd116c219cc0388a71057e0b044ad881f026e233c6a7883b0a16331439d8e1e826f038c0388bd1020e2e7c5ec89d712b6391c019812e81931244064412f97b200844eb8bd714e22b045bf8bcf0ce62d8448b82bf17ba1634038881f04aa2aec1d28cf515ae2d2c5ed833714aa14d4365898f061a052c18182251209041e4618ba10d761e5a071cbd902aa01c2041cbd917a219cc142850a80672f440718bd117b22d84038881f0042275c3398bdd041a00cc5388b9f01062f3c6ac850b110a115414240e380662f52038cbd900e22f5401080e301db170c12a40e380422f4c0388bd5041a0b5c0b98bdd143e2f644eb8bd10ce629c45b08b9f1662020c5e7878b11362d4c285408397aa083426780e308e101c65e88033904e080a010cbd1006600845d0808300e21faa041cbd915aa3c44616808281cb281c50589a281072f645b0867313a229c462e80ed140e37ea038c02100662aec5ee8071179e209c4f18efb104e1e8464688dd11da2a5c5e986bb13c62f5c5ed853505ba2e847598e550a8e256c54a8b3114ca043453d8ad701ee020c0728321063a0b1449c876f114d01c601080331d6600cc413829111da2e8435d88bf00422f245e98abb17b61e8403840d99be20bb2038c9e312b62a540bd8a6507d629ac53d8663020e) (ReplayFast.packedGroup 6 0x2122074c01300fb31c45e6406b91aa23041394067a0262f745ed90050c42019a013c00d179e1e2c598802718ee2264035807d20262f747a68e2d1c32145c56e8ea9118a004c40f8bd71e7203cc4ad8abb0c4a2f6c80285390c4239a457f80bd1cfe29f44468da90c3603645ec8f8916c21b5c59e84cd06060ec44078da717022e7c1178ad315aa1dd40588b25030a3ab40118d01169e26c438789cb12822f8c0918145204a2c543cd89c902aa3e7a06ccbd700b6067a05ec01317ae2f340348a9080d700347168bcf1c32145c56e8ea9118a369c5c08139179a1e2c598807d17ae009c0358abb200a2f6c7cf881f18ee22640798f391e9a256c5cf862515a62b54586809b1cfe076c4468da90c3602c47568e17164a02cc5ec8f89045a275c36b8c791502340456f8b75028e25047d38d6d138213340d28a9f0e92188c11840b3801a2f3c40f8b9f15a62b540588ead17ae2f6c8028f391e9a23140d380b31cd208ba059cb25103e22645a7813708e634040a383ad03c604d47c5870f16c20f8a058c8e71926284204dcb9f002611bc40f800d1662035463880a717b230d41388c7880d7207c006878b166231dc0098bd7089a2aec6828b7b17b62f6414a895b18522f3463883af173e278c1818ad714122a4c022849c804f003403e801317ba009a033cbe30281009e5e98bcd048e029c237829b137237c4013806700d606c2022cbd7008a0e341a2408f97b6016c5eb844d01aa2f3414d839d1b860bb40478f231bd101f65eb801300662f3202cce2d1c322e0428b8bcf118a3bfc7348ec28067113419085c7144e27d2009cac7002500ae03e8bdc8027004c198810b12b6004c3d08b3117ae2f6402c8bdd174a00ac5eb8bd9006609045e680c700b201241408e71033602e4115841e8057331c56b8ad315aa03dc649844f10a22f5c019824112b6004c3d08bcd00b22f745d280870056066466886f908961ebc74f8a8b0de618142f9402b80262f34053829b17ba166c01980c717ae115c02c804905023c645d28e711086026c69d8bb50b9a0c04015877c8137256c52c8121013500ce5eb82dd08ae256c00987a1179a031c02c804917ba209c5d288c1157602c400988c117ba1aec1e48032816322a456b8ad315aa320c3e780f7192618141e48a2f07d62f4c15381af0d3501660098a9717ba0164009833112b62f4c2c7820d179a031c5d28bd9017a0e4c5a88e4718d101660098bcd17a60a6c0638bdd174a2f5c02c88cd01d22aec5ed80b115aa128456b859b15a6335c05982fb08f2029c09583f9106a379410983010252152c1b08111082614b2059cc9314321374511884c81632b5c5e68bd700b22f745e981fb17b101660068013179e369c74081db17a638b470c8b810a2e231477f8ea9027224d45d28bd701e63f1c6298abb17b6401402c80b117ba00cc1258bd881633ce41988f9f17b23e2c2068e691502380467681471a1a11cc77e81b5028500ce55d8bdb17ae148c5e98bcd053600cc290405992b6004c5d2842880672f4c44f80871a620362009cac7021609540098bdd09222f5c0c98033179a031c5cf8bd908ae15e416e8abb072630cc5a38b53091a0e842028059179e012429a8a8f140a0814574877d0062320a02cc2dd1dd2057446788448067092c5ee8bd715762f6c2918bd900261704290816b1599004e08580130066016412a407d82b613d4059890680b32f6479b403384aa00cc756800d1c5a369c70c8b8106da05445e788c5027221b45eb801306ee2f347948f9f01e63f1c5ec8f8b081a39a40d5898b15022b1c4628b9f17ba09ac5e98e7f113238045a7814f076211cc6868989007f051c55d900480672f3c5e68013018e2f5c006803316c2275c563803e80672f5c0098f29179a2f645638032807f1e2c5e6847917ba01f424782fb17a6207c5818af7177a05dc6e8817309e6080402c830080670c6429182dd007e2e7c5ee807d0406123c2a18bd30b42207c55d81d50dd62e3c2fe826d01620c02009c00d1b4e2f340638f291d5a2f5c08682810066092c009403384aa2b5c5638bdd1576401429a80491e9a38b40a8836d1f3e2e7c7e38bd91f16115c2068f190daa39a41728aff006621b45408ced028e343423983b10c363ce2009c10d179a2f5c4148abb17b2115c0248253189a2f640cd8281018e2e7c28d8013054a09ca086c00d1c5a369c0a8836d1e522e7c7568bd701e63f1c5e78e19118a2aec5c08139200a21b46298165049604320b2cac704aa3e7c5ec8f8b081a39a454081ab19da3bf40b28146821b2f5c0798ead001a38b46d38e1917020db40a88bcf118a04e44368c53157640147948f9f1f8e2f647c5840d1cd22a040d58ced1dfa11cc6868ac705ba148c5e78abb200a1e2c7a68fc717ba404c2478be3021a07cc41d88cf15a62bd41f58dad08623ce43348b25149e3ccc6b6414797ba404c310814683f7099c02f8ae10536021c13380a70e0e0bb2095c0a70255026604c8a82802714a45ed82dd1e16123c22b828100923c640cd8965064a0c7c1158309002639b4772824102b237bc2bd84fb038e01b40fd810110760ef42f98e47067d08ae19284571e3217440468101024e1be46f941af814e166c471418597b206bc0c286d71e7a3e2458580ba8327117c29885af032502b613b80ad045508c6396833c80b3)) (q (ReplayFast.packedGroup 6 0xa245ed8b31002603540138023020e2d2c02e8bd3103e29b454a8d0717ae00dc1f5806b060e392a083c01301aa009c011828101d22f3402e8bd3054e041c4de8215022311bc0448bd6821b2f3400980d5004e008c14080e903360cd42378a1b11ae116455d8bd917b62d844eb8c75093219cc78640e98ae206a202ec01301aa009c01184db1799009e02e8a97004d039606a8241011102662438c99090e1cbc3ac87f50c6a1b5a02ec027103e003459880230502004c06a8bd7009201745ec8b610ce6042c04c878b0f4e1e943ce8d3518ca346c071c9dd02ba220c12f8ca110fe215408f86f5029502665eb8023021614d402e8bd90026275c04c80db864602f62138e7c8133009c0098bd70046012404c805d17b22f34237810b006e003459880bd15a62b540678b9f103e31e40118281002603541538d1b10a6334418380db1dc60fac36d863f0de213fa067cac717ba256c4eb86250ce62d8440f80cf0f9a090469a8c6505da2eec0ae830704be0fac36d8a7101c6052a067cbd9173e31e42d089d708de2d84598819519a210e418380a307d60ff4166863b1bae079452182bd0a4e290439c40bd97ae008c00980ad97b20b2c4eb842680bb004c06a80991f3e2f5c07980230092113479c8ead004e207c44c800d1e9a0a04716838f081a02b408580370a6a017420f80fb05ba0d145e684211e3211bc73f8b9f15762b1c56b900517ba1b5473481b70c3a26443c18da710da0db430d8a7d027a385c5928f1308e634040a383ad1ada3e2c5b089d7160638245da8251070e00c4384877d078e1252056cbd70026077c5e6409997ae008c0248013089a009c40f8b31050203546828b7b17b22aec5ed80370a6a093407d82dd068a25d45e684211e320ebc576809916621dbc013802300260a0406a8d1b01373344453409981320016108878b0f4e28e4181824f0172001403787088133009c5bd800d103e0ebc6828bd9004601965ed8b31049a25d41578c8e804f042c0118c75004e2f4c009805997ae11340248b6313e639f416f82c0804f2f4c0118281002603540138bcd11de11bc0ca81990872368463440278026035451c810b00462f4c1408bcd17e223bc0138013033600345518ba117a60a6c5988307073a2f645b089d1158e19cc0328f1107d62f7470e876f12be18ec2d481d901ca1fc415a8917150a0b12013c341006d008e02c8027103e004c5e78023001a1c0c3c580d516622e1c146863f01322de43ae8ddd1bf102660118027179e026c5ee8023004e00345e780590f161c0c598828d0c7e2e1c40f875910fe0c4400980d50132008c013800d179e01643c5870316620a3431f8b87179a207c009887f01aa2dec66c846f1bf1026e08e8bd881330a9c5e6846f0efa0e3c6fc81270696380a02cc027179e008c00687030f16004c5988a7f051a18fc5064027979e233c0138bd3179e0164009895b0f162cc455d8bdb0c4a14e45eb806913ae008c03ec44d12f6013403bc4271219016657a8bcf004601063a187ff0f160f5a013cbd300262f6403e4023958e009c011800d179e1e2c00980d517ae11044048bd9173e275c017881f15aa2b7c5698059160a2bc40978a71008101665eb8bcf0046004c06a8b9f089a0c5c6ea8bdd074e0e8c55d8bdb023604b2013c0230026009c028cbdd00532f4c17d80291799009e0118bdd17a6166c5eb801301aa0c5c2268dd507e211045cf83a707460ea44048bd917a62f34498805f0536128421c8ae1015900960b082ec80472b1c009802300b22f5c0128bdd179e008c006878b1662004c40f80270046004c0128bcf00a201660358bd6804f3e7c63b889920263d347168e190a2e2b7475488c501e62aec5ed90050c4234542ec8e6917b23e242bf8aff0dae2cf401384cd06060c844c880bd1502369c79c8e7f00b208bc5cf8da90eea2b4c56a80b11dfa06145928ead1a0235b45a789b11f4e1c3c4a089c917c61e6c0ba406b842e08541d2844d17f227d45e64051801a1e2c598895b16f6207c63b8a9500a22f7468a810a80a32f644eb80bd075e0c0c51289270d12268c31d83ea804f004c5eb8a911799008e0068b311c5a2f3c70c851715ba3aa43c58025113231dc0288bd71e7203cc0118bcf001a01445eb80f30026113479c8025103e1e2c5988c771132009c5ee8f4d1c5a386428b8add1d52231406a838f12b62aec3128bdb0a722c345e68f0918e239fc5cf8e6915ae29f41178da9111a1dd430d80b313c634145bd8ba900ee02645948a090996075c2028ee715d201aa011cbd91f12341436b8f9f1b4e3c245c080591b5222345408bd91a0a00343c58b3115762f348028f9f18ee1b5c7c48f39103e22647a68b9f01362b545698e7f01623ab470b8b25045a340403389411f4e39a401140518026182c5e68abb004e004c06a846f11ae2f644eb8bdd17b6123c5eb85230a3e109c0284025804e2f3c0098bd3019e01a40098bd7089a2f745e9859b16621e2c06a895b0c4a14e45e68c150abe11bc63880a70536286c4dc8bd91be201ac5b08439060a00941f5810f0cda04342e640cf80262f4c0348bcf004e2f4c0748bd915762f6c5ee801301aa2f342af846f014e0a6c03581c5182a091c6e181b30a0e37c45b08bd30b36004c5eb844d1a5e033c21c8ad515a60c1401282ff021e19b4180810d8d42) (ReplayFast.packedGroup 6 0x35f46bb8d671ad2357c6ab8d451a6e0dc46938d230e15000e487800280571cf400140078d46001a014c695000d009e3498006804b196c00140238c9e001a005c645000d000600185f90001002600485ed0015008600485e90015004e00485e3001500365e887eb00422b1c5ee80130046170c06a8bd7089a00945b08029050201243398035062e275c01e8d05103e2aec56b8bdb05f611ac5818f370a6a045c01f802700561e2c0148025007a2d8440f805f0ce60034598805a807f106c1fc807500e6040201ecbd317ae004c01a8317005201242268bdd004616f42da8bcd119a00f414d810b006e14d4509821f004e2b8449c837302d202846788eb1046900d6014802517ba00d44eb80130046170c682881f0ce62d842e38b9f001a2b545818abb16aa2b4c5ed8037007e0034598867316c21e2c02d403f807e0c1c3f08bd717b609045698bcd166203541f586fb060a18ec31282ed10be0b54051804b179a11bc153885318c2319c18880508097095c6a0885500a100fe5eb8013006e19cc5b0811319a2093c20f8c6505c2057437a884e806b2f5c01480490502004c2268bdd004603545e980350b362f3460a846f014e00fc085853500961c7c219810e809704942e6804b04c2304a02dcd5910a621543fc87bf0f763282028c849108e0b9c23b86910a6d00fe00980d517a62f3414d802917ae0094339802316c2274455d8bdb0a6a014201acbd316622f5c0148049004a004c2268bdd01aa2aec5ed8bcd007e30542378035014e30d42e682d91906256c1c28ace80a32cc45eb8049089a10bc21d895b1b86107c1a4810f022e01844ba8713060100a6009802317ae00345e78051004a00a402d881f00be16845b88b75173e2aec5ed8f2d17ba0bec18b878b16c211342e3843713ae37845d88ad70dd62cc42758ae303fe1e2c5eb828512b622a41ad8e83164614e448085d505be0b74333405f8026008c2e18b9f18f10146009802900a2016e5e78bdd004a00a401f8bd300b63ab440f8b9f15a62b54058405b9e723d345ee8025179e00a401f8bd3113200346d38e7f03b6385c5928e2d1c32145c4628eff1d522e0409c8da90026008c2e18bd701e6223440f8b9f0b8e2cc455d900517b63e7c3c58b61005e275c4ad8c7915be2b545918b75013204ec02d800d179e1e2c00980230b8e2e7c45485390b8600945b08bdd005200fc5e9881f13ae2c0c21d84371e723d347168e190a2e231477f8ea91b4e2e0409c88991cfe076c6d4861b17ae03cc4468bcd08de2aec5ed8bb50206354474880b280b73e2477e8ab31a02051c4a08fa71ada2a7c0ff8867134a01c201fc013179a11bc0068023173e170c5988abb17b6035401f881f04ea31e201fc01301aa2f34237829b1b86029c60a859b17ae113401a8df118ce1734191841705e6045201ac0a70536166c5b08c130d421afc0624029804a004c5eb844d17ba008c2e18b9f01aa00d45e98029062e166c0858d2f179a3054466805f0536029c5708df118260bb42d2892f01de284a014cbcf004a008c5cf80130b8600d45e9878b0b8e035455d8bdb179a305423780a7186a029c2378bdd0b362e7c21b843b152a22a45d68ad70a72180477580df1cc500965ec802500523cdc0854029804a00347168da702a20db45e68f8b17b2004c01185c317ae03cc79c8bdd0b8e2e7c5e78e19118a2e0409c802917ae004c0128317089a2f6414a8bfd173e278c55d8bdb00b6207c5bd8a0915ae20fc41c83e5021100a67cf802904d6103444c8e7f0216076c6d48e6915b238045408775055611cc01f83ad031e05345a7405b97ae00945ec8bcd17ba2f4c56b81fa804b2f640098023004a2aec5ed843b083d00960068b311e9a38b46d3815106da3e2c5ec80130046170c5eb80f31e722f742e38b9f179e3864462878b052a2aec5c08bdb200a04e401280230026171c5988bcf15762f6c5ec8bd7052a1e2c035881f16f62b5c4ad807f0c4900967cf840d12b634bc3128ad71cd214e45698ad51d86016c7908ad9150202f444c881f004a39fc70087751dfa2c942398d01028e0eb40f180b11d5900965ed805b17ae34bc5e6846f01aa05bc1ce8ae1011e009205ecbd315c2057a03fcbd9173e278c50480fc80d7008c00985c716622f3c55d8bd917ae0a543c58bcd089a2f745e9829b071e11bc4ad80790b36091c053862515ae03b429c807e807f1acc01f402797ae113402483171921008e01380230026017606a8bd7089a0c5c02e8d3b15762f6c034c535017901765eb83171ba9009e0098027074a004c02e8bcd004e008c140810d0046066c0358013179a01a2035c05d104e01745e988e7175637045ed87a11662256c580806b179a009c5a8811b105101ae02e8013179a009c011828100d60436386885080d72a54009805d001a1e844ad8b31179a11bc0138023032a096c413806b002601a6237802700d2041e5228bd680d72f4c4738b7b075e285c5eb863f1e76291202ec0270026035402e8a39042a008c14080e9042e2f34088405d979a004c02e8bd3103e041c414802716620354011828101d2256c086862516a22e7c1448bdb00d6046e0098027168e11bc2c6853912b60034598802301cb2f5c06c8bd90ce61f340728307014632ac1f583fd0c0218ec6eb87f51352290c15e8aef053d01ae5cf810d001a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f202fc9ab00bd08a6357822880e727844ad8b9f00e509c65ea829904dd05fe54e8a16800300040bf863d1a8109a631e88eb04ad099e5d2882703fd098e343871484972e7c4b1824a84b320b4215424b8d8e096201fc24b1b4600fc72641d597ba07542a782fb18c603f212dc8fd0c7a1fd20becd3b155634f2065cbcf0ffe1d14065412382fa048a0d8caa5036109664f18a9914b1048e3c8812284ab3694084c06b021104d609a859684a304d44a2412b82561eb208ac1151c99092e01f8e4e825f3f4409741e38d5a078a110cb2f0441052e5ea88eb0295092609c893a848f0e3c5d8423d9f9e04ba11cc63d0fe108d650a8a8705d9079631b81e4836b06cc49581b4834b2f6c48e81a4846723f45304141828225120a7c14d029e33a2118ca7114bd04162dc8fcb020908be4ad8a9d14b108b654e819284572a7438a4229953a336a113c06f0c8108960f681c6844323ec30c421187fa31241fd420f91ca2daa102c38f01aa11ac10c40b38e4602ca101c71919021c72100c63d0e3107fe4758a2e836f2f640db891a82971ab4459414197c20502082cbe1020904e61f6813882532abc094411587da0452077c3ed01dd013e02783ed029500fe1f6803e82a3013c1f68150829f0fb4027814e829b0fb4027814c82870fb4027814282130fb4027810883f700d44bf412f97c204ba09acbe11faa04d20f9c6c313da29620f1c8c303c500f601e8bd483cb1aac3d287e283c723ac3d088ba83b72f641c785df0c8104ee02783ed029a2fb209bc81f104e2f4c10782990be1037e235838f07ed00d61f6813b01be38b45f281db0069037e08a8034809f013c06f8627026d013e5e78bd7026e013c06f41db81de00fa0ecc6c30d0a22e20ebc19b1789015654e81b48073015401c890a83ab1c6c5ee41cf88c210fa0e2c2ff0fc2070636386370fc5008e36186c705fd002e00580230e2d06ee1d0867307a106e65bd859d080106165e9867f030906de63d8666836b2cc431e87e1142d014e01c8053121504863428120832b11ac598819483672cc431e89a283631a2c03f418f804e063a0d7c0270f0206ae11082390e2d067e5ee859b05fa067a013c227004e1c5a0d4c1cf145505165448b3e821304241b48144834f2f3c18089f7008628aa0d2ca891211067e54484e4833b0cbc19482ec832b2aac0c9c9a70c79063e0038916831318d459889a6830b22044824177908a08a43a341758cfe1c8c390403b8076177a0b7c04b014e1c520b5cb27100a1fd20b2cbd30466304411a416197b227ec4fb80910c81057e025868707f505564b18a58825304a43d1414f829e396a0a5c14b1c6d05460a58e30829f15540a6c5150297050c0ce408f93d219a4183882d0d0e023a084c10912f1051608484aa8287042427641419fa604d202fcebd00bd04f675f805e806b00d4729413b806a3942084c9770212360a01fc03f1c75045601f8e38806b00fc01a8e3c81df03bc711403f82761ed42ad8553007e04546f5413b81de389a09cc0ef1c4904d67f08134825f3f7c09741059fba19340828fe880bf3b4402f412d9d9a04b2095cecb025504a6763812881bf344c06f41379a22037a09ac947020a3fb2097c943020a3faa02fc3f510de017c76f412d8b161d3402f8edc825716242f3805f1db504a62c2852b00be3b62077c4c30ab200fc28040df896203bc23e40d18f221bec17f863901bd016e0b98ae505fa016c068848281db1ffc076412586a62e4c5dc4123860a037a090c307011d047e47d8359166e2aa45e0411b861e1a9a07ec4e317b903ce188818881971f645e7407597a621fc03a403f8a0600fc6e2806d9b7636f4393406b9af61b346be403f81e603f46d2803f01fa3694079806b0236365c6bf84b101de0ee424483c10f6212146888bff1a2500fe6c88d95007e046a035cd7b019635f2018c06d006201aa028c7ff00a1047651a8a3d17d103f608e8dae81e704746d840ef81de358202fced511fa3b4a01ec8eb115d00d608f87d306d60df408a8ded070203f402f803503720dfc1dd8dcd1b76373c6bd83c30da635546b4803d1afa36f46af8704807b35dc6b28d751b16367401e8db280bf03cc6c2805f0fa903f602f836901fa36746da80351b9d047e7158e2906f21f0c08ac50f023e04746da811501fa367a08fcdcb023a36bc6d28dc91b7a30846dd411d822a366c6cc83c3023704246c04115821203cc6c3410989660dec0778d62820b3f8c5558fe481fb03cc6c584d901de1dea079c4c1094a3594077cd5d0096357a076c75b0fed037e35586170c1d03463b68aad126d03365e9867f0e2e08e443a4007844a001c38b40c591e21fc403f87590cfe0c0a05ec09f060102ce39283028163033406882ec80531c64014871481572c245898bdb05ba0d1a051c7c5038230bc0dd40a18ff231cc3fb409991e223ac47e860717a5023e354866080ff1c54643871680eb2f4c43c8ca910e101ce3578a9d14b901c649589a280d705c42a281e680c32f54150827880bf00d46e6405b97961da2028c75b0ff1012e34680ab17a500f66d28104806b00d46db8da5007e00d41bf83bb1b6e00f46b38d771b1200d41dd81b91b6e00f46dc8d9d1b3e36446c28d75078a359201fcd7b183635f201ecda51aba303c6af403587aa0d9c1dd837f03720ed41db8d8d1b1e) (ReplayFast.packedGroup 6 0xc22018c0311e71017e0fc805e806300c470d80ef007e0ca413b8ead17a2098a018c2ab03a20cc401f81390212369406380ef1c320a0408a8e2d17a2233c0bc8ead04aa018413b8ba7006220ec5e882ef07d500c601f8a9d0d5e08c45ec82e90d7e03bc70c804917a63a04104820b17a239a40fd898300620bfc33489650ee60bd2018c03f0d5e2a74174883b01de38643bb878515a22f740f2803f027204246d281151c5a0a840778e19031a012429485d10062043c16041e59152256c3e781e485572f54463878711d61ab45d587b683a30cc401f81390212369408a8e2d018e03bc70c8281009211340e88bd11cd207ec0bc8ead00c209dc73883330d7e2f444678b6315c2243416782d117b20aac5ed433397a639fc44c8982866300d47348e77130209dc198412392be048a198cead17a205e2196c1090271048e31c8122851b05c40ea40ff81fe335440c828c8657275c0158ad516ad0ca601a8740834f2f5447481a68397072c2fb415382da054a14ec44905390c9e2a584fc84571b0c342822a805720dc0154255807e045407781391c5a095470c432386661eba18ec8d5118223d218ac459088a09e2189c60105850c365ec82a685532b4c1f58ad5055107960f283ea80c3063403041c18f4a258c0e0417591e205d2184c19b0cb105d631e8a9d02e90b0e4ad82c285f3256c17c411b8e56046a17fca9d03e504ee4f6813a824304844a842fd8286155a17cc2c316620aec116429d816a286a147c28f053a2f9a11ccc9509ce13940b98b3904710bce5988238850b1194202828482df0e3c0b742ef8cd20762174c45717b227844eb8a5e85c7027c00f423193ae08c2165c2cf1a650ac623582b0851b20844448c4282cb18f40b2428b97a2023c1f54271a00a3272112c5790726164c2b9420797b20e3c5144047808e08920fec0290e32081c18141ed97ae0b7474741b99eaa39741388f6280e3255c03840078c7a001a093c30316da07f43fb40818f5615ca02bc8fd1221010e50482f3037100c60f68057024e010c018808084e3397416589be84232f5c1908d5083d32f5c19082e283872f3c0ad81e9038504ee3328679117104860a1812080d704ec0358bce803f007c00c8d3b13ae0a341084115822a38fc01f80ef0f19098e41382ee8297052c5ea41e783ce2f52122c28b05d107664f681d882df177c14240b5816a2f5c5638bdd15aa2b4c5b18317085a10d44b282450f4223ac0b7424597ae0c5c4b282c30c022b5456980230c7a2b1c5ee859b16c60c74191842d087610d421e82450f4e05bc47e88f114c22f3c3c480d10be60c1c5fc870700962f446d68a6882df0b0c3008023153a18f42cd8b9f166205bc1fb89e31442299411587210dc61b7c39181c50bf6287c50b42459d8209bc13888fd04c6091217ac9f317b50bc62bf83ca8243048472c42ef9742078a11acac707d62aec5ee8305046a2f6a176c0b306061a0438e4149897a056c25d83cd1a9a05220ebc48f0b8e0cb40eb41a7834e2f520f3c7b719461782031c2ed183e018c0f342eb95563a720ecc83703b101c654a807085d3116c29941c383862f3a171cbd7088a31320ebc52503ad0aae33982aa834f1ab4373401d82860b8a00dc01b003200740d342e797aa035456242e3849239220fac1f501e50b861908a90845718f411542db8cfe192216cc63d005104be7dd812e82cb23ac54e816485af19ac37242d5999204aa0a5c8c302950b4e0848556859739741748ddb12ce310c05f41b18c7a23c40d8413d827a24f202fc05f127909de02f87b2822b0454719403f807e38ca096cebb0259099e18b8276838b25840e2403d807a2f520bcc6c904cd048e0bc812284b70a6412d4191891e06442928b98856b276415a42978cd20a5a163cb33025d070e0e18bfb120505660ac89f08527265c7d5829284ab09540a18bc71b210b0e54e81b2800323c4000424587ee012c357822a83532f3c0c6824503510b0674a8e970be9080e3198202857b2f5405887e6857314e431240018ebe000215bc1f517cd0a4e7df8141047a327414941f99d7204b2051c1f901450ad6336881d03b10ace475823885630e3c05ec5df01790abe31887f2817b10041fe82ef017904ae75a812a853f2f5c4808c01069900f6475803d19461eda131c29f0c7a2a9413142ad81aa1b3411742ab97a22da43b841b58c7a321c55282ab0d5206d2155c6810e2d0aa618280d081972f3c3c58b0901950486716812083132ac40c4412182a219d45e1806a805719ac0904025804a00ac0004025954a18f438a8025053f1bec14f42a793ae2e7c152c95b04510a7e31e8aa5005206d214bc81d024106fe40681be84fb2f5413e8418829f09f460b406b987a01ac0a742938cee1dfa09dcc3d00d604ea027c06b009d05460358150829b01ac0a641fb987a07ea01acc3d006a3912148caa503650a362ef8bd884f32a744ad8a5c83ff09e40ff42898c7a2cc43fa428795562a641fc4201953a08020b2c02902fd04a638c86e30fc502fe4aa8128816f02dc05f8164850b0ffc6088400826f209c5ea80d5031a0a0409b427b80d63694036814c8287050c03542799046209417f4143828601b213bc81108d6377a13ac12b1c2905660ac8bf884e7008c1174105966a0412095c9ab025504a64d58128825b26ac096413d9356)) (q (ReplayFast.packedGroup 6 0x2b5c17d86a502da10e465b8f2c81632e7c0408bd300d2207c2d08c7880d3042c5ec801b01a23cda00dcac717ae098c5ea80d1031a02c455d8bdb173e2f4c084801b103e31940ae895b13ae01a465886d91de902c60588b9f01260422058c26317aa034400d8bdd17a6042455d8bdb01622b545b080d10ce6207c3e6878b1662189437d802a8213042c5ec801b01a2107a058c5c70321006e563801b173e024c058401b95ae042c00d8bd680873e7c20681a880372f640218b9f04c62f540688281031a012422b853505ba006c5cf8965008e02c621d8042808f0bfc154401b803631941208a2b03d607bc09f8ad315aa074c0e685f704e634ec0a44043973e010c0498ad7008e2f5a049c9d70391011e0858f8b010200c41318ead01a22f1c6d2832d008e386c08482310f0607e4021807312ca2e7c17f824b17b210347cf8fc717aa0a040c685350482097455d82070a220c9418f8d0b0df2089c15e404782162f6414a80d1008601cc0248965173e0bfc29a8abb1e720d140aa80d10a6a098c0218073173e2f745ea8281031a144418f8159055a02c469d815302da024c58e8047171d05667a682631d5a03445e38da5065a02040218965173e0bfc1258e69007e1e0c0fc861b20262f747cf8bd9081a3e2c0188c530ca2265c7e390050282091429a807317aa0a040c68ac504fa0a8c0ac8cdd071615ec0d2415987622acc11e80c703c20e240d085f682ab2b4c1f5879103821f3c454404380862e7c4b2822880872f5c56b826301a20b9c0218bd5031a3a6c0aa810a80872f5c5cf89650452042c2168b9f04c603445ea818d1d362f745e981dd01a214d45ec838f089a012440f826317aa0a040c6804302c2071c0498bf9060e0aa20aac15502b1034656b80d10215068e18988b681a303440d141dd93da0aa20e5c95b018d07265698ad504e503460688bd68343188427784f115122afc1298b3b205a12e40e540d181a2058e667895b04510346563844d17b207240ee8bcf03422b1c6678bdd04c62f541ed80d1016a058a068c26317aa2b1c5ee83db15aa2b4c6678bcf17a6207c4ad823f04c62f4c5ec8bd5158e2f741ed8ad515a6333c5e7878b11522c6c1b78bcf052e03420eccb730441072e13889b483430a9c0d081a395aa2b4c0e589ed0345072e5cf827283472f3c15441a184c62f545e78bd717b20a540d181a1158e2b4c56a8bdd1a660c1c0d180d08353265c1704169825e09445cd408f811e0aa20aacbcf00920a040c68c65145606a425d81ca81c31b0c12c4081958e0a9c5ec8bdd01022aec5ed826317aa34542e185c5153a256c0f98b5102aa0faa040cbd717ba2aec5ed849104c62f541068bd31876163407082b513ae15c45cf856515a62b541f58273060a34bc04040e197ba2aec5ed849104c62f541068bd3042e08545ec839305ba2e7c5a88ad315aa05a413983a11a66076407041558d8e0552171c5a109c1092e12583ea85c30504170416997b2115c0b4404f82122f9402742e1956626c411e8c0283f707ec4c142db83f6260201ac035130105161d088b88027004c0a2409f8d5e0caa00bc6b9013d005600b8014859f0b3c5e9413b905a04ea16bc48f07b5081e82b820705aa302a027c04f1c910b4602681c48453275c1144219871e02d410c4293955611ac26e412d8b8604b2103cbdd17b61884802902d13163bf4328829283872f64224838f163a09ba0accbcf17ae14d40e18bd905ba107c224838f176e22940ac404397b20e3c2038043040d0b3e44082da825b124409642c19d020b02095ce0b025504b61cd857916f904ae7408e891cf604b207fc27501fe04aa160ce0b058109de5ee859b04ed09c6138901885972aac67d416997b20b742bc83ca82a32f7427a849102d2163c272406b9c5a075c0a8806a85833a24095414b97aa209c0a541bb8bbe06ea155c57901010a1e6d2806d00d509be5eb83010b4a103a0f3cbdd09ea079a12ac14308b9079e0b480fc83af38b412a409f92c62612042cbd913be0b5a01ec8d51182197200fc8fd11d609ba00ccbdd05f6150c042848f1e2a0064375803d03ae171c2cd8bbf02e609dc4e6801f16620bcc15988fd03ce142425b89191022027c75b41e7861a2f7417d848f1e2a006437580851aa2075e0428bdd05f6123c00c859b1dd62f5c2d28073054e225c5ec409f835a00e201ecbd50d922e943d0803d17a1007e3d0878b17aa075c5e74019803e00645ee848f0b8e334c00c874e80d7382c5e1806a803300645cf89d714e21abc57c8a5a803f2f545d587a111d61b240f38bd080332f745ec88b5091e166c17d8eeb0032177c04f8287003e2e7c66f4143828639244898c3705f904ae734812b17a10a86323812b84ea04ac792429d9b4a01b40a8411d823a2db2146c231181909de1468bdc82cb1b240b24109821239244898c3705a509561968e3512262b7470d82d2803b2f3c70c88c50039017e0fd823113021e0c02f424983f608c44c08c0d00bd013e196804e825b3a84096412b9d4204aa08ac1151cf100d608a8034807f00fc73b4231807e39e20fdc03f006901ae0358e748287050c1244139828604e2084c1090491005600a82ca82eb1abc0ba413b8d8604ea0f2c38f0539062e4f182e2803f278c00f41538316054a015c9df005507462df82e0818f2cc411640618502) (ReplayFast.packedGroup 6 0x642378bd9081a3e7c7c58d910272007402f8017046229cc0fc8c530ca2265c7a6800f179e3ce430d878b119e2f5c5ed82dd17ba1884802881f166240b40019013071e040c4ad8ad716022b4c56a85391cd239cc16a8f411eaa20ec36d85f307d619a433d8893149e13343758e5d1aa210ec0424019979e04da007c00f17b2000c01c800317b22f7400c8bd30b362f5c0ef801715762f6c247852305ba352c0214039979e2f5c01c401995762f645ee8bdb091e00ec5e78d4b000600642cd8bd70a460b740ef80170087256c0398a9d0586031c661860108ea34ec64f4019903e364409c8bd717ba2f640018abb1cd202c401f8bdb091e148c16e8621200a3ab40ef8fc7002e3d342068f8b1f3e404c3c181f9027a314c3288997028226c400c803b97ae000c5ec803983be04da00ccbcf1c36066c6a581431ce60b5477e8473047a256c5f180c1020a08dc43f8019059605f44f589ed0fc20fac35c863b09fe395c175813080332f745eb81df0eb2256c40f88f1153a0b0c03a8a551986012c69d82cc802f2e7c5ee8bd9000604cc5e8801917ba2f64001803917ba2f64001826b17a600645eb8445062e0bbc00b403984d62f4c17786af08f20bec5eb813716620c54117895b1576005c5e78ccd1a762f6c56b8c4f0a72040c0f686d501d5005e5eb863d1662256c55d8ccd17b60aa41f5853915e60b745e78017121900660018bd917aa2f5c0ef86af08f20c645ee8315045e34ec0818137179e14a47798de706022aec5ed82dd1e15000e0018ba10006003e5e8882703c5000e8098bdd15762f6c3108bd9081a3e7c7c58d910272011c03482311b4a01b4035887b05b63ab40fc813d001e314c3288997200a000c7e3814113623ce47a68bd11c5a024c5ea8b9f009e3a040318efd1e8203cc239902d047a2f8c0608105037239a4048400397b2003c0018bdd17a6166c5eb844515762f6c16e8bd117aa2cc401c8abb17b6003c0018bd317a200645ea4039973e0b0c54e895b007602d4300819315ae2f3c7758d53053e08ec04b873280332f645eb8445153a2f7424785231662166c16182f912b618040c98eeb00721abc5eb83210a462f6422282dd0f16233c67f821103d2076c0878701003225ec0594039979e08440ed80198642111416e8c2b053e04fc04587328007011c00788f10586256c0ba822b00060152007cbdd15762f6c31090051b2204e4023806904623694036806b10f60b6c75681f9027a38b40498f8b17b2404c00c8bdd05f62aec5ed8bd517b22f5c69780bd17a6166c06f80a5001e2f645ee82fb017a2f4c2cd80df00962f440918ad3055236b435a400f979e24e401c800f0242099a00ccfc7173e00645cf804e80332f4c031801913163bf48168042817b2f5c5ec8abb17b611144788bd70c7a2cc4115895b01fa2b4c1f58b91179e1f8400b80f480c73a047448bd3058209d45e88cd5160e090a027c6af11e22cc454e80010456080413c87770dc60702023cb9f00da36446d2804f1d5a2f545ec8bdd17ae04e4031902d15762f6c5e882dd008e2aec5e88bdb17b2207c07e8bcf0d5e2f5c29a88f10c7a2a744ad8315045608045698ad501a21f841f581c50252395c36e86e114ca03d45a282f91a8d011e5e9828d049207e40238bdb04ee2f4401d8bd8808f2f3c70d81f10a6a05340a480bd1f8e111405a890d1aa62b4c56a8b4104760c1c0e2403b82461e2c5ee859b17ae0b74357895b058622a418a8ad715a60aa402386010a723bac6d686b5071e02d401d815e81fb23c411582a880c72f545ec8bdd17ae03f4357814f179e2aec5ed848f00e608bc05b8bd300c6068a05bc6af045e27ac4ad8a9d03e61f8413c863d11e204a41f5406397a60a645ee81710b3614a46988545063223fc46d818b023e379c25489f70602018c10580b6829f03f409bc95b008d03f65ea8bd717ba0b5c08540f3827a014a05ed01317ba2f6c802862100a639a4150403997ba02f45ee82fb0b36082c104826104ca16d41c7846b116a04dc0ce824701be0a1401c8409044608740b786eb01fa056c0fa889c817b0a0c235838f0412082c0ce8c39092604dc2cd88b505f62044668803918ae2ec405e8327050a1bac111821d0812056c07981f7056d05266c8814304f60a1a090c38f08d62f5460e85b517ba0bec733859b048e124c14284090b9e0cbc0cc80390562079c29e8121113904fe1918938826f124c49c4121851e053a08fcbdd05f6153c07e410f871e06ea03fc181032e01fa084cf9f081a0b1a068c725040502c601f82da810b3e7c7c987a90109027e40982ae8123364404840939b220a72048cda500da048203fc30305da1a04358823300fd02167d3816881031f14312407b96ea047a034c13904a9014e7c58bd918a6014a00dc01b021500ae08a8c0c8037006c0158ac704ed00ae0158b9f012600ac5cf8bd917ae0b7422b8ad315aa01a4048840b13b609ca034cbd917ae115c068804905ba320c1318bd507221ccc0e540539dfa010e328804280572b1c00d8bdd02e2098c5ea829901a20a040c68c17041604dc06a859b17ae19540248b63089a0e4429a89390d2e107c029810f060a0b7c5ec830116c20fac015808500f61bd4771401b958e042c5cf801b01022f4c0348d0501622b4c56a82b500460fac4b08293013e0c145ee81d502ce))) (q (q (ReplayFast.packedGroup 6 0x2f647c58029081a07946d28b3105a609a40958ead1cd204f4629802d1c023bf405f880f02f60d440218bd900523d34206838f08923e2c0038311179e2f5c79c829500f20b9438789cb025e04d401c8043005200cc190800880732aec033402f979e0102014c0b50409001e003804301aa2f5c2268317101237545ec83a915aa2e7c4ad8a9d15a6008c66d402795ae335a00bccd717ae0c5c796821304de2ce415c821e800f2b1c00d8b31179e1e2c0218007002e256c01486bf041a085410b802717ad00a600b8bdd179e001c00d878b1662010c40f8c7715762f6c68a85d917b215fc0314027874a03545fc808915222aac478863d142e03345a181ae802f001c01d8bcf008603545e9820d007a005c5ec8b61016a2f6402180d512b6006c598878b004e18945eb8a91148a2aac0ca82f9013218f439c87f50ce206ac3dc8736804f2f644eb804301aa256c00d8b310f16009c0e88bd6804f026431e8a9d003f009c50b401797ba00e40214007979e007c003801b1662012a003c0430c16007c40f8bcf003623c40038bd916c22be44eb888315be2dd45ec878b0c7a05ac1448b31041e0be40bf802f0baa19c400b400780361e2c31e88f102d62cc40218449071e2a744ad89f5142e00a40038a4911a22d6c5868124803f2f3c00f804780362aec5ed8bd317ba0144029401f80862f4c05a8bcf00762f4c186800997ba166c00d8b310f16010c06a8449071e079410c81cf08da2aec161804717b6180432c848f04a609fc29d819f15122f9c3bc82390012086c00f405596621e2c0c986250a722c3406988568077006c5e7878b1662017c63b805500762f74021881f12b62aec3128bdb0a7203645ec8b6100c72cf418182f880bf015401d8bdd00362f3c0218bd300722aec5ec8bdb00a62f5c31e895b16620a445678601144224ac0a8875500862f5c22680b501c22b541688a1280ab006c5e78b3100760154025c00111e21e2c144863d1662256c0bf862515a6012a02acbcf003600ec5ee8053179e00ec55d8bdb00a22f4a029cb310f16256c17c82c3045a18945698ad500b60284093804b8f82012a028c01b16621e2c31e820f003a2a945ee859b00862f5c22680b512b62e7c4f182c3045a01c43128ad70c022b545868eeb00461d545328a13058a013e0268efb105a0712025c13b038900ee00d8b31179e1e2c01d8bd318ee207c5e985130a32006c17c82c311e20c0c30082f3030a05cc171403b97ae00ce5ee859b0086289c289851d0a3206b400d8b310f1603542268033039e10fc0238abb08da0b0c5ed8601125a14ec4e984e115c22afc0b988f511fa0bca013c63d007629240c740078c7a23c440f8881007619fc003802714ae294438b811b00f61ca430640478f0e0594364895d12ae294c0ff4043973e256c54e82ff15a62b5401181c50de6297201fc8f103fa1d6430181bf0fe5005e00b8916805b3a045e98e2d179e386401682d301fd00ee54e82d8806b23c45c340118f162cac008402d83ae38b45e78e19118a0b4c6724021822a00d2001cac70005004e6b68108802303b46398050800700843d08003005a00445e9801317aa2f7401cc12d021500b65cf8bd900421e943ce89dd054a2f62010cbd1000600445e98bdd00262aec5ed80210619004e3578012804304b40a5401991fa23ac5304011803200445cf80b680272e7c5a8822e80232b5c5ee800300321634009830d17ae00442e1839b157603f45ed8bcf01f60aaa009c1a717a100260048021002500565b082f08023004400a401d954e076200ccabb17b600745e98019061a000c054401d80062f5c00e830d00320c6c1648f2917a2207c5eb8003061a006400e831b17ba0bdc2c6847905f6315c02580f8803b2f4400e8f2917ba0c340018bd71576035c00c8082803b2f44001830d072600645ee8bd701861634064800317a200645ee858d01860c345cf8bd7179e02bc55d8bdb0af20b7424885350d8a010a00ccbd100061fac4ad8b5119f22a72001cbd104c62e7c00c800301cd00660018f2915ae2f5c55d8bdb005a2f3c29a8bd917ba00645ea801d00060272016c00317a2023a00ecabb17a62cc45e8881f000600b200ccbd100322f4c0018abb011e2f3c5eb8bdb0a6a2f6416e8445016a24345a081c1051500660d88002802f2004402811c801f0b3c04f830280070a9c5cf8bd10fd6098c00b8b3100062f645ee8bd7001e2f4c2cd80a705362aec5ed82dd00322aac4ad8ad715a62b54165817d0db627b42f982eb023100665ee8003002e003c5e98018801f3ab400b800317ba207c55d800f16620064555895b15a62b5416586db13da17cc5a282eb01290066053859b17b2315c189400fa00a2f6c44c881f001e000c00c8e69003a11bc5ec840d1f3e3e2c6c8813917ba2f5c734803f0f0639fc0fd81f9027a005c6298651132e00e42d08bdb0c424014007902d1e9a000c809838f0206037470d81431ce60b5477e847304a22b5c4d880f7135e0b941a1896b1296409c5f18109017500e601c8bd917ba2f5c5ed853505ba03c40018bd917ba256c5eb84451e92005c5ec8bd717b614d416e8b3108ea08b201cc01717b22f745eb8bdb0a6a0b740018ad701ee010a00ecd91027200fc3c188991cfe07ec0fc813d17ba188481690131f8e014c16a8e730286386c09b40198006) (ReplayFast.packedGroup 5 0x140884009808600045a3846f0b1a14e44ad801b1662001c0724005800a2f4c00587a50011002e00d80050c7a2f4c478881f00022cc44ad8b4b030a05fa004c8f104560faa002c04301aa0004003820d12b6006c26d8019147201845cf8b31198e2b5c5ed8225168e002a000c001152e0022000c009103e006c59880070502010c06a8bd7009200445ec8b610ce6042c000878b0f4e1e943ce8d3518ca015c071400197ae001c085853500222f6402189d701b600240218bd7000e0124002801117b20004085803700362cc40078ad315aa23c4067400f97ae001c02180ac8003001c140804317ae012406a801117b219cc5b08009103e006c59888f10002042c29a801f0f161e9c3d286591a6a06f44ee815d1106097c650887f10aa003c37a82be803f002400d88f10086007a008c04301aa256c5eb8007009211345988281021614d416e834500223c6455d8ac715ae2f7436a8733045900460038bd7009214d4021844d05ba03544ad8009103e006c59882810c7a2a740d989a7057611d4008878b0f4e28e41278c65017200fc037815d0db23bd40ed40118c7a23c45988189018900165eb80070092010c2268009103e2cc414080d51a0a2dec5ec8abb17b600dc29a824d01f60b741a289750362108478c83af15da0014598876f0012001c021828101aa015c04d4005800a00245bd801b103e0ebc6828bd9000e0192004c10b000e31d40048bd300860162004c0090086035400d8a3917a62cc415981730022002400d8b310086035451c895b02c9004614d87e91051002602180d5003628e45e9800705021e7c47a88fd003e006c02180d5000e2f4c51c8b310012256c14088f511fa0bcc31e8257153a021c0d981931c960aec1858010803f2f645b0800a80232b1c5ee8ad500b5002e5ec8a9d13ae0042004cbd704c6010c06a810b17a6001c030879f0036010c06a800714722cc431e801904ae002429a8049089a0a24552800b166218f451c801904ae2a94126807f02fd002e5ec8b6113a219cc441800b022e06dc4b282df159e0d143aa862502b6028a005c5d3141e002a008c63d1662256c00f4009966220ac41680250df606d2003c009179e001c00d878b0069002600d8bcf000e00445ee8bd3001208345e780070ffe1e2c02180d51662096c18e80cb17b604b45ec89d7016a001c5e7878b008603541068bd70ffe2cc412d831d12f60134218853901962f6c226807680132f3c467800917a62f3c010804312b61e2c5988abb17b6189429c8bd7016a275c003807c80432bd45e780070081002600d8bcf1c3203bc56e8e2d00563a045e98007030600843c588c50086)) (q (ReplayFast.packedGroup 4 0x40141d88a7d08e609d41288b250026051a004c0430002006c5e785c71662012c0298bdc800f2f742cd8026800b010c5ec8bd7179e1e2c2268005000e0c5c01780ab009a312a003cbd700362f3c00287ff0f162f6459880a10eae006c3c5863d1662083c55280430002170c00e8295089a171c5cf843b13c622a44ad80710156013c02a4005808600042e1810b17b22f5c14a8bdd173e0014003881f16f61a2c55d89e31a062824021800115aa2b4c56b881f17ae0c5c2268bfd17b210dc0118015114a35340a286eb046a09b437f81570385001e002810b008600045e78bd30b8e256c3c58bd9071e2f5c2268bdd163a166c56b8016800b042c5e78bd917ba001440f88f115ae256c00d878b051200045cf80430b8e2cc4552863d17ae0a542268b010326285c29c87bd0f72011418786eb099605da002cbcf008600042e385c3008d0006000800700860172000c04300020e94021800500361e844ad8b3102ca00040038281021a001c0cd8009000a006c021895b16621e840b2800e80130014413801b000a2f4c4738bab1b822f6c3d08b3112b62c04005816500022d4400488288017001400d87a112b62cc40b288270016010c007c46f000202d4083400b97a6239c5bd83af0c7a05fa002c001008603540058a39042a001c14080e9042e) (ReplayFast.packedGroup 3 0xcbd10fd6000c5638163003618f45988bd900860e3c5eb800500920a042268bdd0002171c06a800711e22aec5ed841f05ba320c1268009022602343208101001632d2003cbd9008600145ee8bd3010e001c085400b95ae03da004c78b01021fd2003cbd701f608ea002cbcf000a05e47564005800a042c00d8e2d179e38640778add022a010c00085c317b22f5c14a878b1f1600c42268f390b8e2e7c7cf840d071e01e47348aff03f22b64540800917b2010c5eb8bcf02160e3c14a844d00f22f7418b8bfd0dd609b4137800717a60bbc15440099e9a002430d8187030600d455d8e131d02))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x8080808009000000080006000000000000000008000000010000000000000, 0x808080800900000008000a000000000000000008000000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8080808009000000080006000000000000000008000000010000000000000, 0x808080800900000008000a000000000000000008000000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080808009000000080006000000000000000008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080808009000000080006000000000000000008000000010000000000000 (by simp)
  refine peel_all [52, 87, 157, 158, 175, 204, 207, 219, 227, 235, 243] 0x8080808009000000080006000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080800900000008000a000000000000000008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808080800900000008000a000000000000000008000000010000000000000 (by simp)
  refine peel_all [52, 87, 157, 159, 175, 204, 207, 219, 227, 235, 243] 0x808080800900000008000a000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
