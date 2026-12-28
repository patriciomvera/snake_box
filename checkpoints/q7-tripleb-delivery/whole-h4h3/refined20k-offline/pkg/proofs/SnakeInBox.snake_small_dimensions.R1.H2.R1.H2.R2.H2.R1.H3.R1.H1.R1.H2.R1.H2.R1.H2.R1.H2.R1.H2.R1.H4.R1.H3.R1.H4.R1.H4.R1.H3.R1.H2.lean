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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x299c5f44517875e0ec41814503858227fc280ca2d061113b618f8302811f023c42244d7824a049c18344d5875a0eac181423597a608d4615823085832f644fd82c113fd13061d0839f06050dbe1b78375060d12fe84990a2871b0e3477d44bb871a3be225cc38d1ded12d61c68ef489670e347794187830e3822254c1871c0d128e0c38e04893b061c701449b830e38021a2c3451bf5122e1a28df889130d146fb4487868a37d2242c3451be50d1e1a38ddc89070d1c6ed4481868e376223fc3471bad11de1a38dd488d3002c6e6445f86ee35da22ec3771ae9116e1bb8d7288b30ddc6b84453830a35521b2c3651a8911461b28d4286e30dc469b438586e234d21a5cd27070a0d2c68c444b870a3452220cbcb126510c65e5876888572f1c3a7442994b632f452f4427979a029c210c479022d107e4f18a9514b10fce3fd8c770ff10f861d3830287bf1ffc3a187d887bb0c3433689d90cc10f6608d8bcc87673c344988f0e871b3bbc0008ef08717377c3a58de0805f2f3408b802f02390dce18689d713de2f641afc08d010d0d6e5698ad506090d366a68d4f069319d45e843479ba20c3c6e943459bde37c40b9c7650ece2f4c0b98bdc8683377c6128de0833b382c706819d0f1a2f3a0c3cdfd064e37fa071c6bd01c62f52084cdbd1b76307c6c8400b801636dc6d3400b871604241bb8d79069e35ac1b98d5b06ca352c0c38345068e0d241a683410016428484f8cda8017002c6744341868233da1a6c35b1a010d261a68d0e868f0d2468f4345868a34ba0c3c35f1a7904261bb834f030a0d941b88d8d1b1e35ec6be8d771ace35a46ae8d571a8a34dc084834b068e345c68c8d131a0e061c68241099a4e34840848bcc87170ddc1a781851b42368c6c883891b1235dc6b48d551a9a30246a743899b2235ec60b8d7c870b0e14681830b1a090e161a38d0686ef35b41888d6e869f06141b98d58830b0ddc1c2834f06960d1c6948d2b1a46345c68c8d131a0e0614682438586e234e21bbc3651a8d0dce1b9837106be34ea1b9c3651a910dc669880031a650d9669f830d1a810d7e1a2834f1a590d161a483451a390d261a683491a190d361ad834d19fd0d6e1ad835f213e427466c435f8016339a1adc34119e90d3e1a2834b1a350d161a483451a150d261a6834919f90d361a6834f213a426c66b434f801633921a6c34119e50d2e1a283471a110d161a4834519f50d261a4834b2136426466a434b8016338a1a4c34119e10d1e1a28cf9068e0d2484b909519a10d260058cde868f0d046764345868a0d1c84c909719a50d1e0058ce0868b33bc1a0cbc919d5002e5e28cdc80130024635800a867f0024634800a86770024633800a86730024632800a866f0024630800a800f0024620800a800b00145fc8006864f00145fb8006862300145fa8006800700145f98006800300045f88002861f00045f78002861b00045f68002861700045f5800286132f2c5e38be4860f2f245e28be2860b2f1c5e58be086072f145e48bde8603002c5e1800885ff2efc00542ed9776002a175cb8f00150b865c6800a85bf2e2c00542cb967e002a164cab100150b16557800a8587250c00342c19282001a15fc93f000d0af649e8006857324ec00342b79272001a15ac90b00050ace48380028563240c00542ad9202002a14fc781000d0a263bf800684d71df4003425b8ef6001a129c779000d093e3bb800684931dcc00342478ee2001a122c76f000d090639d800284771a9400342398d46001a117c6a1000d08a634f8006844f1a7400342218d36001a10dc699000d084634b800683e71a5400341e58d26001a0f0c6590005077e32b800283b3194c00341d38ca2001a0e7c64f000d073632680068393192c00341b78c92001a0dac647000d06ce32280068363190c00341a78c82001a0c9c60d0005061e3048002830b181c0014183800e18140024181800e180c002417f800e1804002417d800e17fc002417b800e17f40024179800e17ec0024177800617e40004175800617d40004165800617cc0004161800617c4000415f800617bc0004157801217ac00541518012179c005414f80121794005414d8bbe00220a5c5dd001105262ed8008828f176400441318b52002208ac5a50011044e2d1800882231564004410f8aaa0022086c5530011042e2458008820b122400440fb890a002207cc311000903be186800481db0c2400240eb860e0012069c3030009033e17f800481970b0400040c1857a000205fc2b9001102f615b800881770ad400440b98566002205bc187000902d60c180048167060400240b182fe0012057c17d000902b60bd8004815705e4002409982ee0012042c14f0001020e0a5800080ff02fc002407d817a001203dc0bb000901e605c800480ef02d4002407581660012039c0b1000901c6057800480df0214000406d81060002035c07f000901a603e800480cf01ec002405380ee0012026c075000900fe0398004806301c4002402f80de0012016c06d000900ae0188000805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x37346e78389020635f46de86d31a9d040e6aa8d6908d235ec6dd8d5d02062f32234cd771aca35d46c58d9d1b4e36ca229c4531b0a11a40848d9888bb11a4084845d1b3a36d40058dce8907067470b43419c5638a42418e190682386a241c3651bd2122c254845b833a38521b2c4830e26116c6da836508ba367a389cdcb0e23116c6d78da688b70d946cd8d9907120dc61a58d8086cb0d2c2298d868697116c388871306ca0dc4387834a8e270d346a947118dce358a387cd210c7e348a386cee1000e3b8a385cf1b000a3c72384cf2912ca3caa383cbcd1fca11f47f14705a0762c4481e42af855e418c34f9060855f0abc5ed46f5a1060cfc842445fa1160024846445d88a6362c22f86e7069e359a229c45d0dea0d3422946f58dce35920cece0b033a2f543d68e0c87673c3c1d98bdd05fa3c32115c22b17a51bce2cf830512ae2962378cbdb091e155a375cbd116be1d2442246e79aba02a46af46e59b7636f4371c7350dc31cc418446df8eb61fda36ec91b13211b6e440887f0a590b46000831d05a20b1a36bc84b17a11b564ef866b0cc11b363b68aad126d0ace15983048d972f445b08846848b2f441248245108d1b263fa86c303b20c22360c6c1112a176a363c9f917b11b164218bd08407080c5f346c38fe2091c3fa46c19132227429646bd813e0c1a358ce951d2e22845e846ad9f663ed43268a3f17b10f861d183e08d570fdc06983fc8d530bec27046a7979e066c29481be8d4b2af455f83048d471f545e746a1848a093c3f9469f96d62f42137cbd5041206ac2e3829b04dd1a760b7822a8d3725644af83048d3313cc27a83068d2f033406883028d2b09c413d8c3f11751a4e4fd8bd88d1b15e424c85728d1714041fc86879476290418444978d0e125c5668bdc8d0f2b045ed4685901e2fa2340c15b0b6d19fe5ed84f502b6131a33ecbdb09ea056c264467997aa0a840c685528cef2f7417984f30ceb13ac61484e48cc72f4c0b4823f0459197e5478a9b17d11976179841507f1196e5d289ed0d9e296232cc7370e722fa232bc66b0df1167e4f6859e8c372f543c788391161184e4a683048bf327ac2fc45fda0d2168483545f9929a296a2e9c6b513da296a157d06120c617f45b18bd8845f28cc5188308806b223c5f44027809a009401385d3006a00e208fcacb15920c1201dce451cb500e608f8bcc806f280c5ec40358ba600dc0268025004e186c01a8bd30eb22f3c3ff8bcd055e048447a878b07e500d601b8bcf161e186c01b804d004e009401a803b0ba62f4c5e6812111ea00e45e7847908fa29dc4a3898b0a5a08bc0f981e50dee1752117c30b006a00ec01c8037179e29dc5e9800d0ca617542fc8bd3045e178c309875f060a0acc32acb310b5d17b65b885ec8ca7198c2d3422f845e089c37b463384e22f52157cbcd0c7a04841578bd5118e20cc319463d979a0a840904627a09a0ce4827461b806e00e401d863d179e2c3c3138a770ca6186a31ec027004a01342e9863d17aa193a329c66f17a1194661c82708c9f2f3414d81208c9b3ecc2068fb48c1304845e645d3806e2f3c5878609006e2f3c01c803b00060c2c2ea85d317a1192e184891b1405192647a83d88c8f2dc45ba85da82372f34605811a8ba729dc33785d28c1300dc5e78b0f006e2f3c30485d4815302a45e646459f0a3e6a321c78b1662252430046419fde0cdc7f846098c7a009c01280350076013401c80370c120f645e68c0b0616000c0548bd517a60a9c53b85f9001a1bdc2e889470b4e262c4d885df0bc61d7c15a83048c6341b4318463d806a00ec01b855b179d18e65e682a1023518de43c8bd28c672f5435d8ba5116917de2fb90768c6317dc83a46058c0a2f62313cbcf0baa2f443a185d08c272f3c3f087e90fa9174e33485d284332f4c10c862717a10b8e17186128c4f21fc43c461b8a5a25244c5461392462f6a306cbcf0faa093c3e9460b97ba33345734609981a2f32303c6bb174a297a302c3cf188e0f42301cb31160118066678b008bff20044028be889ef407c27b90208bfb41842bf90628bf726b463b89aa8bf3262465b89868bef41c419d90728beb2c3c4a48795160117ce41d8839060917964f485e48be32e645e045ef936a2c544c545ed96ea2fa22f5c837106a0c122f4c6b50df1179e5ea820d0b5117964f383048bc72f4c43c8ca910e1177e1178253061117763f88c9b0fe5176e4d989b517d117664988bdc8bab233c5e845d3979e17443a08743060a0c244a68913131117465e787d319361f422e4cb6f16e62fa22dbc4c7188e13222d7c9a5196e268a2adc8c70ab516ae5ea8ba10f2a22da139c27317a9140e2818bd88b5309bc5ea45a793da20dc35a86608b4b139c62684e88b47278c54a8a628b3f27ac18245918b8e17342c4cb0f0f162cc42c0c949160115ae19d85aa84f309e45ea4559979e231c3ca85588acf24544c4455b94ee1aec37c4559979e189458787d286370c6c18a83028127024c33b8bd88aaf2f6c26184cb016613cc18344ed864a13b22a3c5450a8e1fc2047c08d011e2d845ec455597a62dec437455384f230ec13945498816101c1834539972a2d6c58e8bb88a6f224c2964531959e2b44182452d936e26c4184452b97aa170410a81ab04dd149e24885728a432a3454b8be88a0328a4280451b94de) (ReplayFast.packedGroup 6 0x212e0058e50909336ac23b434b90920d2c6c148499afe365a22fd07b08bd12a683c845e891741ec83f445ba0f241fa1b2c3651c75112e1b28e3880170d940058e3c86e3112c71143659092116c254848b06e20d946f548498896389a423c44b1c49117e83e845e8bef41bc2fb42afa0be0aba422d05d055d1d7e82d875e908741643af4627a072189a420d0370c4d1b3681a86cc907740cc3664685a0621a12383d02f0d0912ee7f084ba89733f7c25c46419fba19043838fe88c8319047fa48399f4220d67c688319ef620be7b2873b9e9e1c2e1d98f3a89473c2c251449d9e121272244cf0709111c267818486876712cc384870b1e020ecc788470b8e163c7a384c7091e590e36768838c88ff3b3423f44599d961162386cec708a112ce40c84b30e1a3b1439d8ed68e1b1c3477248199d5e205e74c874d9d061cae736870f9cb21c16721849b9c5e12160ce8e1c88ef37041c2419d8dea067424d84851bc636fc23b419d833a383a37acda90dcf35fc6c9434d9a260d3225fcd110699117e25f845f0dea422222fc45f212112fe25f86e70dea421a373c45f211d189e313904b0e0a410a313c62720a91b3636690490e0a4102366c62720a51a1634290470e0a40fa342c62720a112ee25d87071fd912ee3208ff8897312e43838fea897319047fb44b5896a1c1c7f344b58c823fca251c4a3096a0ecc78c44b58e163c9a251c7091e69127624e84a307663c5a251c70b1e4912763848f328913122424e83b31e2912763858f2289131c247984487890e12241d98f1289131c2c79044878e123cba1c6c38d090e1cec76f44878e1a3bb223fc4bb08fe1cec76e447f8e1a3baa22cc4b908b21cec76d44598e1a3ba2228c4b508a21cec76c44518e1a3b9a225c44b09460dc46f38488889706747094385870a1274243847f1bc90e160ce8e10869b1164373834d08a20e14225870e89571d345e8449f89562f7424f8ab917b511f623e8bcc888328ac51386850a0110c60b98ae505fa10c436684408ccf3ecc7da86ad0e55198618686670cc11b7e3ff86de900b0cfc5c98bb88fd72c3c2c047e797ba16343934153861e12540ac81528fc70c3406180a1010d1b5618686d48fc30384104829b0b8e06ac13d47df861a0294043468197b613d434045f1861a02341ca808680c301740308b310fe1002600485f08caf1acc32b45a7861a169a10cc20d04310f7e1ef8bce8fb70ff462683fe8fb31b3c41283dc82432f34033803102411f5e2008c0d07f51f565e8884d18fa212a0c4c32709ea059c0f4815b0311046e08d80388b6f16dc5ed44e189c22f723e9c87717a51f464398bd28f9721245e847c5908e2f423e1c87517a51f064388bd28f7f1f6c5e743cb87962f623dec33916811eee5738bdc86770cec5c847b9800a25122ebc33f0bad1ede45a8bd48f6722c45ea47af94022f623d6c9fd17b10b1e00082c68d1f02a45e5868e8f5727fc5ec4337866e2ad2261c4c317b51e66187815287930f245ec43cd879a2f621e7c3cf17b10f4e1e98bd8891b0cdc24643d187a22f623cbc30d010d1e4618580328627001418944cb89962f6a263c4c717b513162628bda899313245ed44e389c62f72275c4eb17b913a62748bdc89cf139c5ee478f864e06222aec3390ab907160e28bce837f06fc5e74081800602020ddc1bb179d07060e08bce8387070c5e7423184622f4a116c22d17a50aee00382ba8f071f5c5e747818fa62f3a3bfc33f17711df60048bc08ef722dc5ea4779908a2f4208cc1191799045e08b8bcc84eb09d45ea427784ee2f522a9c55317a91dde18686608eeb22e45ea471191662f522f0c8af17a913f600485e089f313e427e8be68c572f4c43f85e289032f3c3c58b0f0fad012e025862b179d0dc624087111b8a04246e38bcd1b4e36ac6ca83711af6038c6be4773853609ea117cfb3045e3ed23b8cbd51162327445a461b97aa231c30d476f97a219cc5b0874b108906f60de8bce8edb29c435d842886630cac19883028ed72f742cd8bdd02e20e223b4c0df01b60c0a3b3c8c30ce61bf23b2cbcd0552017408b47619c7e201c72045bb801216ec2f0411d823a2f32307c30b129618ec307470f8e1e3492157c2af20cd1d7e1579064869b0d346a846e78dce35823aecbd3014e0aa4115475797a219c43aacbd1110221223a8c54b0a7a2f9a3a7ce95110a3a5a3a2cfb3145e3ed239fc81304020c2439ec005060d1cee76a82a71da51ce67518ea51d2a3a5c7448c3d1d011cb67b089b91ec51cae51b8be88e5321bc5e9472785f613aa119cbd3046608ac27480730d311c965ec854917b20e3c22283d28e472f445aa885310911c862cf84288dbb14b436e83088e3f03842e1827a8e3b05bc4738bd28e372d6c5ac8be88e3317b45f48b5916a91c5e5158a2717d11c565ed82d909e6131a389cbd3014e166c11546d392aa18744c446a98f221e6418242a791de2f541538bcc89cb2f54140863284e32f5414082710907085c10a8302883b10745178bd888d31ea43d5830488bb2f6c24c85230985114e2728bdc8713153c35443778616183a1a7c7a50f3a0c121a3c3f51f3d0d165ed84f10b6d0d064a48b071321061e5e8884d192e21220c2cbcd07b230340904103881210145f3400b8682120c0c3834506ca37b41a3845d08a6002c0c2834f06ee))) (q (q (ReplayFast.packedGroup 6 0x27364e689909573163c2b94ab58142021a1efcbcf0ffe1d0c1ef8c710f7d025e04b808893572f5414c89aa95672d843e5400996e60022558c7ff06112abe80b9024955b2f740b384f50b4915ae2bd856a95572f44440867106952aa62be85d6954f3e4c1c2cfa71f750d2e5e887c519261f2a084c34b02120e12552cf411ea92a865ec8091081618120f8ce3f03e2390254fcfb308363ed254ccbcf060e22dc549c04303892a464cb84ca950f26dc4af444188821fd2542c59b05f60fdc62f8402866f110419b8be895070c2c1814a7f97ba114c62584e894fb2f3453dc0a7022d29d65e88bd9044e19c436542e597b224845e282e494df266c3c14a6b88b612a2533ce3f10263902530c59d0b1a27a252bce6b1ce529565e987590ff209ac31b462b8c562f4a529cbd30eb21f4c13587f8949726dc4a64a4780721aac26b4a3d854209ca51ac17315ca0bf451346879f661a1c7da4a3392de1a4a11dc21b03ca1eaa113c23b044e1eaa004cb2d001128c601b82290d2528be17c84e08c571d643154a2985260a944cb4a2797ba161c2788452944b24844914a1d865e0ca41814a158412082c1814a0f852609ca501c9a7196626a2500c741060927fe5ea8281031a09ca143cbd110fe0a1a321cb0f0c8527f671f880d1c8126665ee901309ee22b480c9027133127ee77e82e31dfd27e619c871a93ef3bf44908efe932f13c44cb49f595762f6a4f7c28504fe2f9a4f4cccf16a9270643e89c09397272c5ee49e792362644161803693ab0c2436e891b139b31c44c7428797a20a1c14086d70e862f3a4e5c2f90ce9271e12d86d69387270c5e649c58a9a13f24e1c2a1022d27064418be8937f3eac7df46c983b206d43fd408981121e5a0bcc17d02f206d436449af97aa0a844d5c1a50b51267e14d85e6821f043c5f3499d8a5a0c24493c92713591206240899b99261a8a20ec41d060d2666420883b0bee210c22d8631095119e633c8bd4932f13bc5f34679850219e24cac20d17a62494642821892ff2204184493f927e2f72151c2a317cd25d614d8bcc92e30cbc19484828f0b1e143c4830492d739cc744495f928632cc4ac494d8c4625324acc635166226a24a6cb0f128b262c656898c928718d459889a6923b19b43bb43418a5a0c2448e834092831d0c3bc493f89de14fc274493d91021a0c3e1493b8c42262c48281d318f21bfa49cc6690eed24de5ea85a9185e09d249ac623131607643514933812a00e2498c61506ed24965e9875910fe1f4a491c989039a2642325cbd90a061404338864a92331404184891b0f5d0866106821917a5245e5ec891f16d21a4a489ca810c4a244633988cf0df1243e3c587a709ca2f3a486c66d0f89242e5ea827f0522154a147cbd504fe0a3c13a42198eb20862484c8c711f11d765e9859b02e21d72483cbcd01c20a6c08b457f96da15fc5ec490583a6073437d49038ef2089c36b490195a60d6c234837691ff13841fb81730152178a47ec2fd143e0fda47dc8c111f31e1c45d41c5979e06fc61181c491ef2f6416d840707a5222e0d581ad07c120e6296888b107123d630c83768f371e7c3cd8304832f065c18148f188de032421f48ef9346269c15c86c891d718741bb48e9892a124c18148e5861214b449489ac91c71d1c3e248df91821e5445d48d997b219c43e5823b0f55235e2bf857916a91c965ec8bdb05ba130c26580b30e4923465ec88b9116e024430248cd859e0b1a464c2f9058d23160ad81c2917f0b4c16348b983d207b42a4428d85020a343db416b82d61e62257c4af095a0c0a45bc1e903da0c1a45ac0e108de10fa34fc5790ae519d633a8bdc8aff1a7c2bf8bda91672f3c02381ed0381221e1998335060521265618ac5060920e62ed88870a5920d67df8fc10c9a3e9c7c48f9285ab0b4c16a883197b229b4349453997ba13c42c384ea867f29d419f88d10a7120be5ee859b02de138240ccbdd060e1a640b184e68d0b408c3424817a00e405225acffd1fb612d23a6cfb71f911cfe7c78fa88e773e3c7d1472b9ece3df21d9c3b31ea11c3e79e8f508e1b3cf47ab47098e1a1c22385ce9b1d610d7e1af8e848e0b39bc74246f59cde3a2a18dc31b1cb500ce0198e368983387c71b44b3806638c224dce1f1c61121e22888391f71114622888351f49114622888311f211146228882f1efd1146228873b1ed111461d9870b1ea50ece1d98451090e12cc78243b387663cfa228c49b08a22064764449b890a205c759448588ee1d3474e447786be1cac743435f86be1c3c738435f86361c1472e431b833a126c723419d8066121471940cd861a004c260835e806711dc0ce8e20801f003c006830b00be0c6c0194087861a0334046820b010d1b9e40681f90e7d194e186867b0ca51a46468833f14fe2c745b38bb88c4f23fc34845cf97662e1a103c5cf040d0d2e1a58848870b0d2c6d583850dea370a23bc34b08ee1b9c6d642af8c4e0aba422c6271089210642088449163406c81548afa03a40a2456d01b2051229e80190109143400c807489d9fa612ea44bcfb11f8922567d78fc491273ec47e148919f5e3f0a447cf851f3922367ae8f7290f33d7c7b948779ebe3dd243ac4a31e910e3675e838c90e73afc1c648719d263a9a437ce911d4d217e7498ea890af399473d484d9cce39f2005c00b1ca5) (ReplayFast.packedGroup 6 0x2f542f08c890ef531e63e18c990fa115fe2bf8bd098ef2f7427a816914fd31d65e6829b02390c5635a8669103a0c52639c19503320c0a362cca10d8931c61c98bd913b61db20a0c9970282051434c4c6b81de0c1a634cbd31cfe1d3c604ce891d3d1e065e786250f011afe35f8c0898cf107c64585a293cb298c6458a58882f2d8420b49e18eb62ccc3f98c9d0fed1ffe3ff87590ff10e7e4f089e506090c564f286890eed0b3e1cf82cf062a2b3260acbd5174a0c142f986cf0bc104a6094812b09f2135a39ccea50e7239fc74446c993162b8436483088d1b0e4c2c9868c84ef09dc60a85a8989f233c6274c6581ba1e425c7c9d7171d318618186970f211e2631d87890c2e0dda62fc47d005d31463c4860e989f29dc31286fa989b275c625ca7114b51a765e9859b0d39312674a889b1d2d1d2e5e78281037d07fe0fd81ff17cd05760ae874b179d310e05187969883030c0628302987f1dfc8054c3397ba15142704c3197ba15142744c2f8da21b3c1824c13822e304c08c4c0785fa1f5a1e6cbd907a6301c1e64c2d85b60c1a613c0a707f9309602c811a981f303c1834c21918619cc37c4c1d979e14a460e4c1f800610541834c1d809206f260dc4d70309305e5b08778981f000c1844c0d97ba058c3cc80b308a5092612487f698171aec604ca7714b530060fd81ff02052ff615388e717fa2f4a5ffc05917992ff6053822a97f30a9c3e942bb82520aea5f9cbf317a1156e312855a97ef019c02681c097eb2f3c0ae81c097e7209c37544cd82b613d426644ab87b201c408b415d82ba12ac5ed4bf197d62fbe01786ab060d2fb67b5872c92472f3408e811b0136016434c48219322248c1618308841f20841078bd297d72f34092809d02392f961c780d508d62ca20fcce3f1c8207e4100830697c711e45f0c0a707ed2f7e16e8bda815f06f405781be97af251c5d1ca7714b91d8e0b9876308a52e1e094812b17cd23361c882f9119903e607c8306970302942f844bfa02622b442085f7097e4064813883b108618c45d18b80879706640de43c997b20f2462b83ca95130c9c18449fb97b22d8458448e397b2238c3d6499997aa1aec5d28770897f12fc4cc489d970e227225ac9fb170e12d2342c4bf0d091c1e25f87068c832e1c32048478716211a384c9f70e1112264fb8488893b27dc24e487593ee21d2225c38b08950dc61c5837080670d341c5803286cb0e2c1b243b3869a0e2c4fb83b286bf0e2c1a6835e88ef0e2c1a6847688a30d344fb838b08a112ce1a6838b096512161a6838b090a3ac218dc38b069a0c6a0cec38b069a0672084c38b069a042242bc00b10ad2136005884c908312fc42042af897e0aba422c4bf10891b3625f86cc907712fc41d48a793f6229a450c9fb114112e65c384b889772e1c7ea84ba924327ec7ff477f93f64002359c6b30d6e0c122dcca890efd0b8e49082e317b10aae2cb854108ea0aac2dc84fc97971acc35b835a97930c0c1f08bc785f20fda5e2c1bd00a6070a0d0c1a103460c0a284c509162218025e1cbd504ee307413c4bc197b20c144ee89150d252efe0d581ad06052ef639c8bbb9cd239ca44dc89f11360c225dccbcd08f204741ec80a300be0c0a2eccbcf0502066c0de42fd85fa17625dbc7ad195a1eaa4eec9dd13be0c125dacbcd019204723dfcbcf0f7e32543514aff97b20e3c2a48604882f29c457f440f881e105c5f34bb3863a0c8c1814bb190662f4a5d6cbd5032a1392553cbd91f1619345534ba997a6166c0b8822c8f03233c3c04ba797aa0a6c063827497330d341c5819d0ec200ea5cbca710d72296a5cac95d17232a545324b8f94da296a5c6c0490a6a071a5bec81f104e2f4c107829904f11f063e08ca10e5120864108bd08b9b17345d08bd4909711ac1c783f680170e2c4258b8d1c5a2e2c5be800a971b112c0054b8b83e238624fdcad71ff50e2e6ef89fb1bbe37845c5838b17a12e2e0ae8bce93f72f6c2558de0897f2cc4822434d869a18a425f49f793ee2f644fd4b879fb22a2c7eb4b81a102117a5bec37106c9246648c8bd893ff2f5406382a113fd2db65ee84e108a605344cb4b21818e066459042bf8c3a1b4c15f898a96d7066c5b3c5430a3d2d963b08e1a96c72f7417d8b5d8a8613825a7c759169b20343fc4b1b83322c6a02ac055004e1e421c4c38917b915462a88545160123160f488c49687118421f467997aa031c33c4b4185fa0bec59fc9b712b12cf655088f7060d2cee4d486c30a592cd617984070fad2cb602e8bcc96572f4433287549653112421f4b2785f611ac20049e797b2279a240cbcf10061e2c2404a2594da289249ec93d17a52c8602f8b1a963f2cc44d14b1d93c62c6258dc03d0f212c665bd89e8962b2dec2ce8400962731e437d49c993922c0c4c84b0997b2248457fc6730d25238e63d80368daf1b5c63c88e295fb151428f4af1931e26443148b110379238e5e8887f11c51b5e5e8887f0e8e1b5a2e8cbcf162e1d242e84ae99622262a573c8cb11a6176a402cb0b10090896273822509d52b961698acc95c3262c15f898895bf06645e74acf97aa23544678273031a2f3a129c77904a61f2a4a0cbd1119e2502566c2f7058d2b260208790839b074c0e686f68b07160c560c5750ae52afe5ea8281033609ca55ec7ff0eb20fca4eac52d13a9)) (q (ReplayFast.packedGroup 6 0x102c04e87da9aff2f5446187709af31a641894d7785fa26a26b7cad31ade0d3c0718ad5060a35d631d88f49ae72f5441387709adf2e7c0718ad302be35bc5ea85f30ee235c64618bd09adf2e7c6b54d6d814e315a6b5c6bf19e535a622c8e9f1d69359e20d87da9ac301d46b0456d8ae215b43194d6587220c0a32cc6590df9315e62b83f69ac71a046ae4c5798ae0fe26b0c6990ec5357e03d8306990f2a9c6434d5d8a922cd41fe809d060d356e0348c18882f105c5ec4ce98eaa33a24fbcbd1103e29c45b08673039a33aa320c1590985121e31f805f13510e2e5ec86731aa105be0b78152869b229c320838b13ee0d342438fcc88b3229c22c4709914e1c2223fc8a708fd21ce4538872871b229c1c643b3914e0eca6accbcd08de0e3c6abc0a70fb600bc2a44d5597b615e424884ca97ef2f6c5e78d4d060605645fb4d5385f617ea6a8cbd916c21a4a1e8c42f086e0fda16bcbd9060e152416b83d09a9f1a741048bd29a9b2f6c18181591a992a2654483069a9b2f6c47486990b6d352e1a48777105a2f42096cbcd018e04b408e4d498f961de437b81b10bbd351e1fe83fb08fa0bf44d647cd97a219cc3e647e781be01743c8474b97ba0bec3f380ad09c1080602182010e9535166678a770ba6344452d4d43814e31d203ac40100ea0fda6a0c3e10606221c4644d3f888a0e3c21f4d3d9502189437c4397871e0e5c2144d3b979a01944e14d39979e01242ec4a579d461ce43a78a569a6f2f34032818497f309cc3288bf8973720cc5cd8b7516a934d629686dd0c46251256dcb1115b62b5c2614c8d8c6a323244dc89b17a123be4ae88ee9a673a8473487049a63257431d89a29a5f130c0aec15d17a134b60be8181123134ae5e8866d105a1de2694c63510061fd2693c617060934965d38bcc9a472f4c14d8231015608aa690cbdd16ba150c68fc0ad09d534760638bcc81672f6c22e85230166132a68dcc6d0dee038c46a82749a3323543bc4d17853608aa5aecb5d17b934565ee81711865026e04d86089a2720ac416830492bf05e44af4d118d720d6a687cb9f12a22e3a686c975126d168e5cf895b0b45342e5ea8ba118f53426053846f07ed229e76188d51d810d964538365186e38d21b2c3651c9930de71f8e41186e38b2683cf791eee276e1cb89db17b1341635b88f49a072f444138b610ce6057446187789a031ad41ee4cff91ce33f66798bd499f719cc48886f9179e230c0cd8bd499f32f545d08cf78f4231ea414c953126107be4148bd083d707bc0f58be699eb19ac3bb4cf381c22f32678cbd116c2207c1a54cef979a11bc0174c6397ba0e242a782fb18c6138a3e6cbd116c2233c4158cb48f931f243e6877899db386c2608bcf1c92392c0f88e2d093532065ea80d5050219465ea865104e5312e1c98c8118962f624cfc99f17a933ae3ab8ce984a60c22673c2a705321f0a672cfbb1f7a1d147cf873a99c7324423e8c59173e2792648c39713ae2f6261ec69b0f1121c61108c9090bf21c442f8e951d2e3a347408c3d1cfd240e53689d714c91bee5e88b5f1205088637d82210df12fbe008801707c20bd423583f69143035407187b28eff2f341f0846f17dd014e5ed84c7038606f40298698846708cc5ee46958d2a1eca25dc4bb0efd122625d88a088b31164244444b88963932453c3651c9d1dfe3bf88a6996f1dfc80644a38c823edc7e6449d893a27dc2518f4a992712747a34921893a3d12320c641124112e67e884b890230394649480f8c9a2f643438811101e199a46ac8d517a1038e0718bcc81af30bc5ea80d704e60a845e644af802a12ba4cac20f1329236646c8bd095cb11e45e6439986520e645724c71950232da56fc3a518e123164628bce8daf1b5c5e84acf91862b3a487c8c317aa23544678adf04e523f63d0890e919b167447e48bf89260be445f40cd801a0332167c4ad059d0c7e18f84a71199314630e8c5084ef09dc5ea4bb7976e2f6258dc0d11635199640e86650cf61dda551c20b01ca0e9c3ef400995460022168c49307460be416844c1908e1302670c66b0d12169a66fcbcd0136047266ec38f164d08d611a8bd299b70a9c14d87c18f822f4a66cc29b17a525864b18961060930665e680391832046266bcb0f15c133562e9835a99a72e946054cd196c22d52662cb7b16a932e606c8796996f19cc48f8b69140932d63a0877899671aec658c8e710662422656c19b179d32ae5e88673119e1baa654cfcf0971329e0d1806380c61e42257c4af159932865ed852f09de132a64ecb0f0c4a2622477c63b11dd326e4e88b61192f207c58c4c9591d22b941814c9381ce0c0a648cae10611323e06a8100991b200c3fb4235853608d2548cbdb0bae2a423fdc1cf03621fea55cc20d15711b165e886c50ef118f65e6805d0c79322e239843e980b036406e830298072f3408e8c030071227644e88a08637067418d803b03e238b252fca7114bd18265e6811d180a1822644cfbb190f24847e586408c732f34032863887e30fc47cf4c6d8dfa31b437f4ab190062ac2641cdbd1b7604cc5e64c558e22329c3d9414b92b627920a4c14b029204723a6cf6118aa3d8a25ac74d09690fa61f48f9e9903276c1c98bd8975f2f5438887b3054e329c118461392a6184a493ca95124d17162e28baf17a931fe5388a6498f7) (ReplayFast.packedGroup 6 0x43a175c46f14f5043e54089d716ee192c2808bdd18e21504261810f076a0f0c1754b8d8d6a0d6a5b3c5070a22144c2868db093ef2d845e849598a26143428585110a0e2d9c18d49178ca209cc5e982a7108721543f84547968602e40278bd50a16141c289850d126e18cc15388d517a22d843398bcd13ae0a6c5e9881f0ac6061c57d89e917ba216442a85470c761bc62d3835a8b470b0411383088ac7207c5bc89e8899b2a045e040fb98da1bfc31481bc8173013c5ea850b0a0e144428980fb14e2275c5cf8bd116c219cc05c85710ad215945638bdd099a168c4ad842913ca23245e6847d09062e645388d5d0f56210c6b386f081731434027891717a219cc5b080fb173e275c5388bd50a16141c28984e5126e18cc0a680b911aa0a0c5638bdd0a8614ec2d1895b0ba62e5c5e6899f17a61b140ae89590ac62e324accbd1103e16344ad8b6113ae160c6d78be705821eac20889f719d2301c4ac4b99804e01446324b8d8d4a130a48bc0fb173e275c53880e3085103ee07d831a905720ac4168bc08b0b161456040fb809e2f5428585070a22144c07d81ef042a08342b88569042e15945e88bd3099a2d843398cf315022f344eb8d4108de0c2c5c689171aba1e460138790922f2f4448b87ab0582130c2658d6702ba1a643e2800300812e36670835a81f7013c5ea85130a1a03ec5a1c04f19f903ee27289370c6602e446a8283074a2f443398b610a86252454085410a76142c288850d167236bc2c68ac117ce2d0c07d89d7082e29ac6dc8975122a2f4c5e68d1319d627dc6a48635164e301c4d443b387661caa2ecc1590bb129ae4a887a51b05283e0ae81c2937b1ae430c86f89233220443f89189143284c6d048438d721ad43524805852209ca391c15d098d118e5ea827d141d0bae231843e855b19347c44251910221fc4e089bd0611074e2fb863114d50456421863081fb15d42bb8be6809f1aec5e88b611502230c4028d0f0ce6209c5d0850b0a0e144428689d712a229940c3877908fa013c3d087b31176094414082ff055a1c046e181150592246c6cd82eb17d234fc4e4404f93ae2a045d0895114ca340c5e888c3104e343c3398b610a0e1444289850d0f4203f46818bd1104e230c33989511a1e275c3d08ba111760a9c5408a6508fa142c28385110a26013c5f98913098e22845c68049089a2b1c1a88bdd17d62e6207ec1d311760a9c3d9847d150218a46e48703114203f434a843f179a04b42b880a70e462f4a0e9c1bd161e189457089450e06074c6d14b9980d61a62027c1bd183a013a2fec59b06372b1c5ee420f9af6083c18d434d9a0e35ec107834c897f17f425f48a79af6083c5cc472b9a0e1caa447cd07111d191668386448067083c01943b3841e35ec1d9435f841e35ec1af4477841e35ec23b44519a0e35ec10788a708a112ce10784b2890b083c6bd8484833b083c0ce4109841e042201dcd7b0075215e6bd8856801735ec0058e651cf917de2fe85f68c6317f43184dd19a0e3e026e7cd7b1cc137366bd8e5e9b97341c7c14dc9950218a437c4dc79502245a6dac95b1b6934be2968a02830f061c69746c18c7e280a29bc6c10a6e176a3c8c0510f21352612982c111b2371c29686211a92280a6e3c2530a0507360e689589b8b0b046d14dc38582177a4bfc7350ded010643f897e801f01040074dc182b21e626dfc04101be003a697c7cb0faa15fc69747e780821f9a6dcca7105810a560ae8778825f0a540978cde9b6f2eac3b64db594e22eac35d8b909b672eac35d88ba822b230c53886bb0bbd043e263810f098604542634db195ae2b1c57e8bdc9a2b166c68a4daf8b1a1a7a6d6c59503d536ae5e78049179e05646d4c53503790fee17c83fa98d701f40348c6a9b4b188c184415582c605543cc4ae393ae33423a6c74d1e9917f62fe8ae317ba41a45c1906a8bfb17f45e94ae3a0d21674835484d9af6398442647399d1e1ce223acbcd0d3212ac2318475132d28066d18700938f05cc2ce8ae314fd1c0637e8c6f0e010a7e14f89c6907b22141218bd28bbf20f43b386f9036e177a30bc6171401368e3bc85df0f9505ae0ac816a9b432f644e78a710f5535ee72a81ef1cad2ef65e98e811d1a2ef20b0c1610c7635ea6cfc067060d257661f901892af255c4ae83048a37146c01b4d9d97aa0a6c6028274832f067c0cb4d9b94e228126ccc70b0e1136565ed82dd1b29021e0528395010d365e5ea829b180a24da6cac5790995013e02786f88f131ae44ae8788896b1cec25a4929925226a2608c3ff182210026c9ce95047e3a5a604c2431cd23a5c7398c089b1f2f5414d80e1126d35f614d819b0502031c2e0827a9af71a6c501468f8d1e083e6bd8d7d01c507be10781ef17a9345e0538d16998324847ac46c797b22a0433986c6929f253c4aa830497130c0c05283f68f5b2f643638cc10f591a3e0848da68c4f2f6453680368423084442c82e10d1e2e143138b889b1b0b8c16e8416870f04dc1c3848c99ab2e5c66a4d67813a359a1e5cbcf007a0f2a6c5cb61103e29826c4c41514762a226c3c59b14c217ac5e94d858152029c2d38bd29b0718ec47a4d79979a0a6c6ac4d7597b60c1c16d855697c3166c5f048f58d7223d2616cc2d0a9235e41834be385f6166c5f14d6f95a62b540718d6f13da167c1a78d749b03)))) (q (q (ReplayFast.packedGroup 6 0x207c4f48d8b14d6104437883d10e47216426887230d951f16536895118451d7e17983068ae7359c183450985f633f2086cbcf17aa1d7c2e1810d041a136e6c78bcc821b2f3c18d875f074a2f542e184db179a11bc070810d0aca14242688abb099514265e886730b1a0fdc208ca6b029b36141ad410d95022f44339894917a616345ea8b390ae62d8449b881f054e0534149810d09a22d0455d8bdb0d3e0b040208ce90f8a23540ae8633098e1e9c284410d950219cc2c687d707ee01d463883bf01522f6c5db82c10c5610545208411061203f4001810d1c4d136e5e883a50b1a136c2488bdb18e21f5c5e64e2981fa132a638cb4318ba31c2713c67f060d302601d8005181207e2712cdbd027236ea711c9511a891d7e538895b184518c615787070bee1d7c245863108bd308e5cf8cd48baf246c51d862689972f6c2658c230989003e06e800e8aef19c45208bb6851714cc2bb828a84f70a8413d428b889e0a2c2eb416b831605aa710c0a909ae047270fc91b1362263a6c4cdbb1af704ec6bd47758eea1eda64fc8c31b121dd664f87748a6f2f4429b8ae70f9538762ed89a69c2f2d842b14c3d987a2f32624cc730c6529ee11f8a7a94cf3a0474f8d3314ce312270ac7090e16090e74a8e971892090c11f873c9c27256c6634e11996e4062655c46b062e32aa0c3c8cb030d299e533803a903b2f4440e86b519d206de0db86f89b532f3c1408da897db37445f64e0f97aa03542724e0d9eaa37ba705ca810cd61a4c5028c5d19b9307e02e83e088c3307c5e641eb916e07ac23080749c1329b44a88a5a9bc311bc6f04e079f663ed4702c411083310645f34e03871e040c3ed4da9979e01246d441e383c638b2700c14302812c861978b209bff07d45f344cf89a2133c27a80f890db3ae423f485d90ba21b44f44dfd881e0fe26c4c81b11861eda20dc41b1b112f1e2c6830309aa2f1a6fdce491b99331e6638b009bf314d44fa48c9976623226fbc19502dd2e261f08b889beb027420d83f89be70bec1f08acd171137c63738e40895f135425783029bdf3dac6e84ded81c6343a330c67b0cc137ae5c38c029bd3126c01d4de7809601244c44de5903a0f726f1cfb31f6a256420c841103fd378605183f6922f2a0448b4ddf9066342a6eec7691885376e01d8e749bb32b6c5804dd780761c12177c54905dd37567d98fb5153e36226e9c75f0c6136265208d889b933dac6e88f929b8f230c6b94cf79c7e39040fc831104911af64738cf685df10041fe82ef0d7936e675a84589b6b0c1c1b783129b5f00ec73a8e8881f3100403a80f89b37029c6914d7b827a2f9a6a4c0a70ec90bd617a82c699fb01d41b749178a5a245a672c62113150ab67ca8fa719ca0ab47dd4cd9813a300a507c7cb0f8a235450747d58e861f52655c3a5089a035421f4c3d814e304a5cccc2f14b5288e26b8608905318b4414491194da254453248d98e1e1caa41ec2bd056e00da113cbd10ce2089c1a54695945a2eda30fc9e7061103fe74a883d1d2d013e0278bcf01fe1e245c645d597aa07bc40f8cd90b51142e5e888cf1282141e46c830881ff29c40278bcf0baa35ec0278bcf1a9232ac28585070ede130c5e88673052a2d844a087cd0f161444289850d179a11bc4eb8a2319fa03844eb846f19562f6c5e88b610ce625043c58565074a157c34f843f1b7223645cf83090d2a187c07f8910944727a45638af517ba2e6426884cf187a0d6c36a80a914461a2c62b87aa9af72e7c626caf9189935260278bcf0f9a2f44289850d03de209c416881f17aa2f4c6a48b9f12c231326a4cbcd053603842d44d179a2e2f4a5abcb5713d135061d2844d11e1341e14c8bd299fb2f545d087708c1b2f3c3128b0f0c190a5626584c70afe0a5261ec15f187933ae5ea80e1135d31b65d588e71175312e1d28c4a983f2e1c0c24bf38e921b125cccbcf1006187c3514b9783de08343d948159c5a20520dbc1b70df9013e02789f496cf05e44a14815896620525a1c6731b8d1e660ae879894f720f4183497f97aa2e846bf41d3855e1d7c0e94959953e0c1c421cfb3082a3ed240ac03b16ca083a2a3c9cf1b690ed632f8a6484d73ecc7da8a9f183e1a1a124c80d10260c220e7c26b0491072674a8e9e836306c437f81a703921fd20d8c1b1039e1fd2027c04f021f29c44eb80b9973e2be466a404f809e19cc5e8404f809e02e44fb8b430a8e14344eb81ef13d2144c08788d50ca22f4c58c8b7917ba29845e8881502ba0ed43e24815821e2d0c2868bcd13ae151c0f780b90a0e27dc4f48513009e23543288bd316ea2f544ac8b7117a22b9c46588cf11a611bc13982a1054e2be457d8b39038620542838513037a18fc31d884301ea306405486f0902b1fd44d388150cbd245e4a286210db9210e4eb850b0a0e144c4f48b7917ba2a045e68abb171a1bc402980fb015204cc01c410f809e2f5405c85070a1627dc5a1854712b207bc2868bcd13ae2be44f48afb0a26118c59c8bd1030e094c3bc815d021e141c28589f70a8e07bc0c3804f01722d0c4eb89e90c7e18ec4218bcd17aa30e4175484397a62164378410f96ce245c141810f10862f444eb89e90b420ed2421cbd310a6210a1e1c62112fd0ed65408af913d22bec5cf8d83171a2994563835b15360844680410f8a16141c288850d150e) (q (ReplayFast.packedGroup 6 0x2ce418d8bd115762f6c62c838f0f42209c5b08a61082a0f0c29b83a3179e0e9c63982c305022ce418d80bf17a22aec5ed8c59071e2f3406487a115aa2b1c56b882716c229845d08159036619b44a78b011622097a0d9cbb71bea1974122869903660c1a20ac3e1061600f41ad81c50cda2d3c5db84150d15134e5e980a718ea1dcc1fc8907024a049c50a85770c7e1a6401e8453038a05cc37387f6882b18d440987f484bf014c2638beb09a6095c0a941b382c6114a030c3a3074e2f34064838f18b2209c5b08a610866097c134841517d631cc5e687a111ce0184181816f179a30340a981730fe21fe431f81b3030a304c26b80a9000a158220acbd30e26029c63a816907f2135c20a8673176d018601e879118ca1a643b180608ac301042f14245979e000c021868b038a09145a64537863602fc55d8ad717422ce43d0895116022c4429b84d11a06131a29bc31b017e2aec5e88ad7179e2ce43d08ba1058625445808b110cfe2b54569882716c229841e18bcd08de34243eb83f717a602a4473862b0a6e15842ef466396062c2c3d08ba1104e0a6c5e98b7114da30bc63688bd0769177e5b085770f422b545698c2f0bae1f64184882906b5158614084490a920f040218127191d14de5e9845991ce30bc2f04385979a2fac5f88185060e028c028830283d70e1425c4105817e2f444138bcf07860b0c22c8bdb17a20c6c05f83a515ae2e840f5853717b60e942c685ad0ac2132c56384d1020914de14589490a9a14fc5e6846f019216345638677020a134417c8ad3099615d45c38c030152027405185370fb211a229bc55115aa2c4433f84c718e20c1c0ac80570606061418582a7182907ae05f8ba117a22d841e18bcd08de0b0c064845906360e9456b858d179e2ce43d0895116022c4433f81eb17c6342405382fd09a20bcc3ed8bf11aaa135c2bb82a70a6e046a0f5c31b08b202fc1e18ad716721e845d08bd1179a2b4c5a58ad512a22c045888b0316162d845ed8bd311ce294c0f584d11682131c6aa815d14da30bc53a8c6d14ca0c2445e865f123628e431341eb97a6239c5a58b6108de0e942c687d707ee02a43e087c31ac22204001830903d615e42eb41eb97421e844a88d031bb1041633b854d185214fc5e6846f01921f5c513845303d62e1c267804300ae02040c28105052e2db22e6c051060d14de31f8b3a8a0f25cc51941c183862fec0e044db99da373225fcf6d1ba1116605f8bab167225443d08cc685870f0c05f831b17a22ce433988c315022d844138a6117961de43e586f91b86177c30c838f12360d6c502891d1c16317416180a91292351a21cc2a70ef5108e26b8c028833170c6554411932e38a21e1cdb7017d0bb66398772849f2f3c14081951b5508ae7a08e0c83c71e84636414784162f2205fc31b03c6166c5ea8bcf1c46051c1058209017e066463983e105f204366848bcc817f2f540f181470412082c61c81ef17a20c6c0868e23017e2a04339859b16c22f3c6408bcd01c2029c2378651023a2f2446a830b049e1f2c3318d79078604420a3c1e3017e2f3c71184da82232f44160882b04a6141a05fc14717a204345b085b90ce60c6c0f1859b17aa2ce411581ef1872082c104824b04ca09844f48dbf0b6a2aec5ed8bcd014e11bc4a48907023a2f2431f836b004a071408880bf1c062edc16f841107f20bf44d485af05da14da208c10b083108ae5e8831b17aa04340f1822a84b7166c17d846b1be60ca45c4422b9c46166c5b0842f086e29ac5e6825b014e0a6c5f0885d09be08aa12dcad306b6344c680424f97a2207c4f4885b0f95078e0868bd116c22f4c40f8dbf049e0e3c7c4825b1e9a386c1b88365109a373c7348e7710be3ab41c6874f1cfe3a347518eb908fe1274396888d0c8a1b746e68e7318d23ad422c8c931eb23dbc6e58f971f3e3eac44b8da702122f3421c831b16862f6c27b900507462f3c5ea83a718e619cc54082c1176e31642e68ad713d2362c70b9057205a29ac20886f10cba216467b86cb0f96057446a827303c6126c01d87050e161c247a18f551ed637447c988351f4e122425f8c3f09720ab47dd872b153e1c3c02985351e6d096e18d854f05f604345e88b6117a6207c6df824f071e0e8c5e78bd5074e31cc3398bb71686316456b89e91b162ce44a88b9f19fa10d42118911179a37d412d8bdb0a6a1f1433f836e84b729ac4d08e2706b6216443088670cf61b2c35087f115e6245a127cad717a6043418d8abb1c562f443398b610b72207c4f48b7516e214dc4a48a8116722e7c67e872312222c4457489910c42186448d86f106b60104674867b0d96232c48b824f04b61ef432f45b997262c2c46985b89c570c6c0868bd315ae2aec5ed8bcf0a6a1c8e5cf8bd1103e2d8467e891108fa2f3433989e91b1629ac20886f10e460fda713ca6b0de136fe6878cfd8d722e32638cbcf0502063433b8a9898472f6c29a844d00920c5c33f8ae786de0d423e2cbdb0a6a36fc1a8867f0606011c0ac8715060d1b76676868e8b9b2f445e98c7112922a04339831b021a207c3e28abb0b9a2b5c5b089e916ea2dc46c58b39179a29ac2088c2306b62e3437883d11622194c42c8b410dba1b2c3e5824f04b6234c4658ae70f7a0ed2638c31b021a2f4c3e28abb15ae2f3c5ed853518472f345e8867316c2) (ReplayFast.packedGroup 6 0x4d65e68699132e015c14b813507b12dae2928b6a99db1a6417884ea99bf2a0431286f68a9b251c2a64cd18cd634f2666c6250d4510e65e680650c7210e41ec4c2587463092151c64511210a4614882a2998b2ac4351478390061e0a65fcb610c9532ee4138cb596c231923d9c8c70f6532ae4198cc4994b06942e3851e8f671acc3d9460788fa11cc3034c9f904e3342557cbdd202613dc5574823904632d23a5cbdd0b1a1d2a647c12b091930c60b38c30990b059c0f34961975625845324c7d89821d846fd40eb819e03ac1b6409b979a049404d4c6d97ba059c27a8a7e98d311ac21f49b980ca11cc4dc836c98cb33345aa4c5d979a049466f4c599186312635d87b2913322645e848c99d3e11fa43ac8c90605216e3cd8a0e8a6f2e845698ad50a6d1d1e490885a895305ec3a384a88d6f1adc43a401b80363122363ccbf0d8d28e619a8a389893006400e8a9898873dbc38f4c2991aa33a2613cd990e9e2f421afcbd106be1d3c6cc4bf5838a2fd468c4c2586520bd2610c0c7157d2d0e4eb8b4298272f5410b80d9126d23667a6872d11b126ee0fa878e84a326ec1284c0d8642350216fc6b305bd302631d860f12ee269a5fdc443132d2fb61538cff126d2fa66dc8b959ce631a25c9c949122d2e0e3d08ba111862f2c1b04b4397a62d0c5e8831514e22e7c1ad86b917292dfe4738b6d8f422a4a3beca9716fe23cc3be472b86521caa5a7c6010f4a0d6a245c693140a0e3c2454b4d8d6635fa5a1c04f00c12cee2a487d695d7028c3ed4ab395020e2a245c40d0fb5117e245845e954f25445d58b00917f250c31a88be9527230c6d94a75813a00e251cc33314711bc644286f092a7254c5e84a6797a6239c40d888e94a72f3c4ac8de31525069e0d3898e93230e944c84a3997aa120c7074a339b1236f2507c63b1a09264623788a48d2b07d418346718ce21a52410ca31104200da4c3c3331bba221a25ccfbb097109ee063827a855b0ab425c49858192322a4bfcbd5033632024b6cc931eb11f8e7de84b88427084c3f149538ce6230c129488f97a61d6443f888e9263135462149018a5a267431a8a028c6f321431b48f5800e2fa245fc1d90fed22962c98c26913319cc46186c490572f34061882a8953206c020884e88b7116c254489797aa209c46189988f7730143b941c98f760722447c637190a2492405cc691b712026404880b17d121d65408619184121ce18b8c8a84f70a040c6827a90bb042424d485b9eb20ec67b78708875f2f541d783b110223122115c22b1f25213679b87c49057028c01c441188222f6a409cfad1f7d1f9e02b86988fb3029c60147658ed21d920fece3f03fa39023e2c70d17d918c681286308f7b209c5e5897e8f5f1b3c2a646bd90361af2313ca6d0c4e31f43d747bb9d022f4c5338c091a651dee6f88e3e8eef15fc313477598e6154a124ce3f04923902395c3af15991276439849c871b0e3424e472390e621d22fbc38d10e9122e2fb848a88b717dc22d471f9b96223a385cdcb1f311c266e58f968897112c6e7436586ca373a23fcebb08fd17c67258dcc8b4316745ee8b830b422f4a049cbd10f2e17c40498ab317b1142e160850a882b031c20a4707994a20aa113c22717b11bc61a58a0e8dc7251c6b545778aee2f622ebc5d717b10b7e16f8bd48bab209c2ea46dd841a35f2350cd1517b905860af81608d17254c6c1420184022f3a33dc40b0b360e3c235809f05f6100a2d6c48f0322149457e428b8b5a0a2a331cb4317b1177e4a988f48733124c1cc45a58b4a2f722b0c391117d10ae0ae842a855b0ab4553400f8332003a0d9c1b30e110bb610682ec8a9b29b45c8453788d2253c58044d3979a2e1c5da448591ce1dd222ccbcd024e309220ac28105d90cee44c8aeb06750fae316893085d31bdc69686e2858f0ba4163418f8646063a1e1c4850e11063e0c787e686c3239c40d88ba825f04bc5e642ff841a0a6c38f42df9036327a161c98f1976261a146c6b50d720c120a5ca9502950a264c2896d0c01097e14487ba848b0d841b18116807700ec37a41db952a34c20e9cbd50536083449b41b39cd21212098ca6d12a2298a05fcbd50b8602fa082c83b0e0e074a05fc20d1b1d01865e78bd1063602fc1e182c315762d844138a6115ae2b4c5638ad517b614dc62c80610a7e153433b8bcd0192041433f84f5031214cc265867502620fac6f54105979a2e844138bcf09ae300c04e830700ae061415381db153230bc1464061967202fc161810517a20f0c29b8c59071e01845e680c90f42209c5b089e915aa2b4c5d081b30f422e84413845883672f4c053894916022c0c585894915aa2b4c5d0882716c229b46178a650f66178417f8a8f117a0a9c5f4811705be18fc5db86270cda25ec480406196720c6c05f82c3020a2f4455d83c30a6e31645e680c90f42209c5b089e915aa2b4c56b8ba1179e018417983eb12922c04588867f09ae198c08e4061878614dc1d18bcf074e31cc161828116720c6c05f8bd115762f6c62c838f179a03243d08ac715ae209c5b08a6100c2134c59c831b017e0f0c1618ad7157614dc5e681b307462f3c1d38c7305021e845ed8ba117a2209c5b080a9013a25245808b1100a605740ac83e106160d6c3368777114a34aa0d9c0bf11ce0f0c29b83a3179e0e9c63982c30502))) (q (q (ReplayFast.packedGroup 6 0xc3c35d8a77104e2e9434583611176167c34e88ed11ba29945ee8a95151e2ccc4d482fd0bc230442d085930b32162c0858b5513f22f9a086c987069226f43d088bb11da2cc44d38a031352293417e86bb104e02f446a8ba5021a30445f085a10b2616642c5810b17ba2d545f3853116b22d6c19c86690cb106be014832112ca2f3c53b8625161e262a0d5c0a700ee00a419a833306ce28541908435087a25940d581af03362efc4c38bcf061a0d242ad837317022f445ec882711820f7c5368b610ef227341138741122a275461783eb178101de014833506660d9c50a8321065a10b421d8435087a259436f8bdd179a09bc053829b130e328c6c78d9d18ea35541a4850f0a2a06bc5e788d501e201dc53b86250dee1be43988a4f13562f3c5ee89b10a5a2ac419387bf060e2f6c1798976935717ec4c582fd162e332427349778d32139a313c62717b123965518b8106922f445ec8b6117811b7e014832d166610f421d833506660d9c50a89ab085a10d44b28bcd04de029c14d89871946363c6ce890718ea0d240d78bcf11aa18fc07886df14ee189468d86f90e621cd452788e48eef0ef41fe45e185fa24bc0864497864e1a0433e83090afe28c220dc71b16a90d9e44b8bd086c70bcc275422597ba1a6411285a505e605a426b424586520cbc50a8329143a31cc0b740c1961e1e2c3004029973e0d8c5ea842d179a029c4838029053610ec21e8965083603043d2879d0f4e16a4651820900020d3c53b859f0d6a299454a8d61063503061b18bd5085a2f3405389070052091421d843d0b122f3c14b8d8f158e005c0f78bdd0182166c54a8bc8818310f421d8363179a2f5421680a7120e106c014863f0536355421a896506ce16245988bcf092e2c0466389a3052e074c5638b1101822f7433f8bd11ad623342a48ae317b1106e01480cb052e16245e7436395ae1e845d58245085a10d421e8965158e2f7420d82fb143a1ddc187836315a630bc5e68427054e0a6c2f04777943a2b5c563882e88372eac3d08ac717ba2aec2c48b31179e2b4c56a8aa7185e106c4f18a950a6f29dc532441b962230bc598859b0f42043417e8b4105e62f3420d82a705363054307863b12ee26a220dcbcd014e1f6c2cd8d55023a045c6b180710c7e2f6418389a913ae106c33e896f0eed091621a8965061a37143d08ac717ba166c29b8dc5175610f41228cf90fbf209c5e84245886a10b421e87a115ae2aec5638bdd05f62f745e680a51ad6166c5ed87df048a0a9c14d8ad315aa30bc2f0c5e117a11f7e63b80150026155c270807900fa1f7c10f8bb88a6f2cc45698ad506b614dc617860f0c7625dc4d4816105fa04326e2c43b087a2e7c00a800d0b122f3c14b8bcc99f302945e68cef054e0a6c67c4d55979a029c6774ced8cfe155a3d9c1b71b89186e5ea861b0f2a17cc3d9422f864e08ba40ac81519d92d365ea882716993256563835b15762f741858c9517b530ae2398d5489cf2f742758c2b09cd25fe5ea85c712fd374646e87ed1c39002647680088f032f3c3548b0f0f01373e16d84ca883b3ed454f841c9b9b2f6c1a480910d320a523aacbd116be1b5a0a0c75517a104fe0a08e01027e1a62697cddf17a91e063a087809a0b2f342398065095533965ed848f132e16da5b5c48f0b8e0cb45b54ccb966234ba1a0c52d129233941a047558cde1d52664c69917b525564aa84691a09328e14d8a150b51195631d86548e23135c11e8b868bc31c4465185e09957332c5804749974a278c6648caa8df72f444138bd10e92230437d4213811a084a3b6cba50ed9372e56b8ac7116531ee23e846f14b92ec615382a105522f545d88c7a9a472f445ec8b61122619cc3e686b90d6a2f02069cbcd01c211bc1d28bd3053634244c880a7005e034c68fcd23060d1e8e0cd87a317a933b67168bcf1c321d846f448b39a3e138222ac8b3060d0f4e5ec84550afa0b741e9412b979a04ac233811c902f19b41a5455797ba33b418342d997b60c1c16c85568d0b205c34245cd8d5617345234dc388fa2a541fe4db79182305a618cbdd060e1a6461840b397b60b740594c17982e2f42620cbcd18820c0c02e81849b5736ac5e8423782e20aa411b4d4b8152352a3b6c9d70ed9105e5ec89d7082d36ae2e088968113025404446418c822f6a523ca47179929d65e6812514e9081e46e88ed0e2d081610382048a371c5c28d45d9979e14942ec4d9f928e34d26c5c8d505021be2038c07d00e20ff26c4ce73177a3a3c52b4ba392a22e8a3bacbd505021dd26bec01f003202742a483fc97e72f444678bf287230e4417c87d69ad7166c2014d6187c22f826aacbcd06061da402f84aa9a8f2c4458781c29a8311ac350c2fb00e9129e5ee82f9094e1a8269ec2f917c131565d0846918a934ee5e7878707bd34ce224898499b32f3423980e11a7523d61a4808d176d07960f2821b176d0f0e51b8e05147e23d20e0cbcd024a33620dece81078503de0e08bce81eb03d407b81bc91b32a0432b4889911220e22aecf3711b10dfe1bf855c83f307e43b08bce816f02a408b40ad816e02b41164d2d98b22f4268ccb790b422f4c05386aa815f07140578d9e88732f34032843902362ec268acc91080e0f32680c549079902d604c80b504592aa62998aa899ff16d42de8be6852f2f5414d8a15126d) (ReplayFast.packedGroup 6 0x2f725c0c49115712dfe2278bfa8827104c6b54b59979a11bc6a14a5f8c4a335a46dcb3112b62c02462c9510c1b2f3c587860c91732cc470948719d1a3a8a3efcb0f19991e667a686598e5a3832306ca770c4a183432c887080e701cc03f83fc8e3b315c5ec4695880e300434a47138ab227d2232c465080a3042380c8db117501de1c780768d7f2eac5d145f985c62d0a0f6c9d714bd079e5e985931a2d016e02d81ed03cd078e46181e28acf29746618a5a8ab32f3406e802b01b223a418d446997a22f644eb8b610ecd09b65e7853504da2f3a21ecb5916de27a2136c8c51172152402381c484bb2a042b3402b958e00aa0f1c66f0e0100ae5e687df00562f42065c5790a4d00ae5ee825d087a2eac35f80e31746330c4ed847d12ca29dc2fc85d308d20364015826d04ce230c54981e30606032c5f084ff8a2a2f4a0f1c1e30e3a1e642ac425d863613fc5ec8bd1104e2f345d5826d04ce09740718561180a2dfc46f871d19621c4a35fc9510d7d2bf62918afc83c705bc0f18bd296ff2f3c0b78b7997a62d0628a8bd0962f0b4c61248f797b20e3c47b4af18a46013c28f42c7859a0b1a411c82317a113fe27f8bcc92c715fc53044ff81c237b227dc96306ed04a609484fb09fe2e1a564c0a71799255e4ab8a951345227e7208e3f1d2a3a5c07f889f0dcd28be5178bdc87932f642bf8b5f17be0f22274c16909d12ace2cd8bc894df2f7429d84ef09cd288e183867713e9149e2c68526833f067c1928ac8941f0e6c34f40e981aa03a448949f982da16922e8cbcf0c4a17424e6cbcf1b4a25e24d5c95b0f162cc46ec4993841a263e5e88e691729261e5ea8199190125e65e7878b156229ba4bbcbd116c219cc3e5497597b2112457f4969853630f24b3c2a711ce09ca3cbcbdb05b613cc14a436386c60c1a04ac3350f21022e04580950f2d255634087e0925b2f742478545155a24b45e6493596062702496c6771862135c495c057030923ae1908ca491cb14a42768740914f32bc4c745b98b422de42dc8d7d1a3d22960f4815b038d22261698c40900f201c1f9487585fa354a42dcbcd0536288a41fcbdd0b1e124463b44e597aa31cc272462f8c5e0dda1b5c14106110da61b58369022d20be1c78b288f271e4c475481597b612443f0cbdb060e1a646e747d98af227d23e9c47d02151efe48d89928f7b166c5c447b3873634ca3b3cbd90d7629c446186730f661d9a3ddcbdb0a4a1a023d7c2fd125e3042236c46d09f91e065e7815b03d203da3bbcbdd05f620ba3a0c19115f91cde3478814841f229c1078bce8e570bec19c41e39066078a38dc63f12ea045a319c8d5118618ca383c46f1a7d112e2258e3f06ca0dc470d8e19186a39022cecbdd0b3a2e12112c12504491bf63f78dd08df734b45ea451b8a362f622e6c5cd1799057e0af885a8df3259c48d896919891b7e1f088748d9f274c3d746bd939a2bc234ecc2b17991a364eb8d148ce331545ea4659926a2f3a16fc2df17a912a60c184a8875f316c1d7417782ee1e0231bc15f12a917864f18c9113ae35f45ec45b996ee3462180c301111115364e7854c8b3331645ea458b8f3e283a2adc67117b114c65598bd88a2b206c5bf450f8f7a2f521d0c6bd17a9084e63c8bd281870e84109408981860222256cbd30c6e1f4a05bc2a7016d10b65ad85b8883b12b43954415883a3eca1e7cc7d09b50dce00e801903f1007e011801f03f10ce62cd83f8861f25e479b41af814a1ddc3cb41ab93da24e207dc6fd11aa03ea086c9cb0605042e6a48bcc817b1f645e64093979a0aa46aa408f97ba166c33b40778a923042014c077174a00a419a833306ce2854196842d086a10f44b28bcd014e0a6c4838c751aaa18fc05e8b31021616bc17e810d035e2f3403b8029066a0ccc1b38a1508762f4404788d511821f8465687ba811f10d42168029065a2f345988367014e241c31f810b0b5e043405e89b700ee0cd41998a15087a2f4441381ab0da21b3c5248a51060a0c3c44389871702024c1a4808f107e04420d5c07717a2209c0858029017a26d44d98367179a0a6c0538ba5066a0ccc50a843b12ca240c5ec8087110e10541878bcf1a761e1c62888fb0a5a0d842cf88ed11ba1bec34e871b17b606ac5ee41af94ee1aec532890313c627b45ec8c1110b615242cf8327061e14b44c3873106922f444618700821b0bf4496892b17c22f72085c029017a26d44d98367085a2f34053843d0536355463a8077174a0cd41998a15084a10ec21a8a951536290c5268a4f02161f8446a810d05022f3c5e88787104e34ec47d83610a5a237434e86fb0e362f745ed81ab044d04363f088d5174a0432085ca4f148600a454d80bd136e26d44d889b306ce10f42168bcd014e31d403b83350666285421d8435110e261c1a481af061a293c521807700520cd41998367142a10f40cd8bcf0ab631445c088e517a22f64383810a835f1dcc46a80f10dfa1cdc5e888270e3628020d5c68d18c904364db89b5136226cc0538bd1104e04341a4866f0ce614b45ec83270a920ff445283cf0b4215fc5aa410d97a21c0450087370e35042e3a08db6817b06bc21e8bcd08760d9c0148335066628540d5877311aa10b405389070c7e31d403b8ba5065a10d44b2828105062f444138a770d7604345e88283017a235414d80a70f42)) (q (ReplayFast.packedGroup 6 0xf22065c3930195084635d86be831730845ea41778b4208420a9c18b02a5037e06e8325035a1e4200ac3a70029025606f809482cb059431b417582ea05da13dc94b0b1505ee0bd889a8393251c5c841c795621d0c3ee40d78b7e3032015c89700562f3205ec85f039100ae0158643017900ae05e802b0b8e172c53b878906b625442e9402b817a00ac06b8e19038e02f401580d715ae25443c3882711822e945638ad515762b4c5878bdd17b630bc47d87ed0fca1fbc3c986a3154e167c4c181a515fa0c845cc41c781fe03d61e7868e81af031c140818d13fe09ec5be8ba511821e1c0c6828115ae2b1c56a8ad3161e2f7406b88fb11f21fbc5e98aa70412082c472402b817a190c05e81c715a62c3c57c8abb17b629ac53b86bb0f422e7c46d8ad7158e2b541ad8bdd0b3e06fc5328a9501ea2e7c35d8a7714d61e8456a859f14ca2a5423e8bcd06b606fc5638bdd15ae236c55d8bdb0be618944638cb11212186c2c88bd3054e00ac053828900520e3c6bc8d3f16521eec306428997b219ac32b812d0e0503d65e7828915762f6c3d08b9f11b62f3c2928bcd14d617cc3358d031b0a2d045e9859b01ea0e3c6628dc281eb0c3c5e7852500562d640cd80f508d10c3e5a68bd085132f643dd8b790be6332437d41c7817a071c07fccd71d5a03fa0e8c86d0719072662d838c817b02f4379415f95ae2aec38a40bd817a3ab470d837106ca03fe6968e79071a21b441c40bd817a386c1b8836513e639fc5e9868f09b6295c24e898f08fd03ce23c8684817b2f3c05e819b0502307402486a71c360dc41b28da70212136c73c8d2d104e1e845d08abb12922f6c7348d891ce6127423f88c3085a340c5ec845705ba1aec1b088bb1d0223b47448e9f03921ac407f849b063238b40e886fd08fa25a205ec7a117422cc44a48b0105122b54569898101e602f44a48ba10f422cc4580830f15a62b5456b8ac717ba2aec5ed8bcf1bf2209c063815f08de031c3398b6112922e843d08b31160226044be8ad515ae2b1c5ee8abb17b637e414d882718ba179464889d113ba2f8c5f0863b1aed17966a88a0505ba1a046118cc9150e254c280415f97b21a04664815f06b617944618bcb127219a43cb80a90c9e216c36040f3985e183c39040bd81e61c8c05e8e1b06e20d947348e771b121bce26d868e8ddb1e8445c40f3817a386c1b883650016217c7348e76817b335c0058e691cee217c2fb87231d56362405e81c70c8603ca0e3cc79199903ce19085c71b4e04241e781911c3102f67568bd1118221c47558ba5104e369c0848847079e31e470c829900920a040c68bcd018e32cc35d87890eda3a045ec8e8d08ae3a8c6fc8d9301fe1bb423e80a7187a02f462f81d101e6071c16b83c902ba34e41cb46ed92b61aec5d28bd11182297432d8a590dda1bcc5a288229a731bb43bc4d338212211a697c17118c521c65e98e7f0e9e21c2696c00b1cf2217a452c5351149295e73c8e8d14ad27ce73f8bd3001621bc42f874f1cd639da0facde303ea07dc703415382da054a4f8cbd10ce6305a369c93f13dd11de4f889f30da506f623b81bc8acf29dc35d8566984f239c69741978a4a065c28f41bd984e06f2694c1731b811cf66418e250e7a1b9268fc6831436267268dc549180d346639a873113a92e262248b88935b01cc183468597a62f34053829b17462fc208dc6851ba501465e6830709ae014408d45978bb6197c4d644fd8b2e13f204dcbcd018e0a6c04d4d01979a031c22c48bd97b20e4c6804527874a149a380c81b117a1c02480c947120100fe01f806902351c3e5e6809d00e2300a304cbcd014e11e4304807d0e55193e5e680c709ae193a25fcdef097e1d343874985889a261268ac54b09f933e6106836699af0d94666c8470d1d005600a80131bb918be308862e86670ccc2b04cc9805635e2662c3bf0776130a229cbdd02d213d4229416f942a05bc1814b138b8e2f92573cb130dfd0c662918319179e34e4024815b15cd330e6948c99191932be23980e1073610fa656c45b0b96117a5cccad515a62be45cc4ca5979a11bc08e489b8306226a651cfb3146e3ed263fc9d1193d2d5e5ec8b57009d31f60938043020126261718988852f261c14b4b5785c61a4a0c8c1911b6214944fa49db96e22d5a076c40701da01845ec423193b6275c1188c108faf0ffc3eb80a90b421ca263cce2d0ec22f7a62dcd8910d91f9e5e684f309ea135c237818517d61f9a62acbdb091e19fa0dfca770ba500b60168031037d1cde39b87048463101c5ec407397a6027c0398230921b356c1b6482598d60db207cc0f909d510565e88825121908be117841485e32f7417884f309cd21e64f18c9117c521de43b88790e9a3d623d9ca1d0f6526d60f78da70212136c4c986bb136a369c08484db1326239c62a49b597a608345e88bab1afd26ce2e98848907339a46c443018d1e126a01ac9b513660c0401a883894672f6c6418e25146614bc4aa499d9292267262ccbab0b3112f625b84bd01ed31563d081ef15262f42094c4d702520bcc33a4c35824a02740914c2b804600746808bd8982b07246dc499397aa3ab44c98db897f7273c63f40cf819e03b42004bdf9c6a37ea5e0c86d08fe264c7554ba39b362f4a5cac0a90d122f3423c8c56971300a447848f991ce23e25c2c59b156e) (ReplayFast.packedGroup 6 0x23440e24793904e1fb45b6478197ba1e045888ad70aa22ab21d8cbd905b62cd44b18c2a82f73a5c0bd8e94836b0ec439641a7836a069a25acbd91f16193425a478d8c1e20e45e0439f9b321572182c39f06091e1e61789028eef19b44e98bb68ecf2e942cf8a5a873712441cd474d96c2274450243058cca0c123a1c03b0e151c865e6846f0e411c1617181c51a8e379a25fc4bf1f25097e71a8704848f091c12f45679756159a390cbcd055229f238ec6690d89036e5e68473143a036c38e439b873615e455c471f9bde1a5238ec06f022d1c5635d871488072f644e884028e2b2e942c0456792a2159a386cc6d0aad07567a081d48d83376c01d413797ba166c3604135979a1a6409b81348dfb2f3423780a7120e3122250c4a1162d075632781d48df32c8c5828b008d7f11f423789e48d470c8422288b483c71cc40f1422b9ad208aa350cdc317ad1a76276851e84873894121468f94f2112453141ed88fa11bc0f6464b94ee2c1c1a0458193c60722259cb110b010e26716821f09660e22314c39b088a21ca240c623090117ce4e7864a86a30b741a845d9886e2f8a201ccbf17b103162a4838f080501465e680c500a116fe5ee84910ced16c64388e6b1b1116ae31f86f88b532f341508d36825304a45ee456b97aa170c2d445478cfa0c1a0f9c6f703e6084a282c7310cde1bda175c2eb179905b60b68c3289332f34237842288b3012c2ec4427842e2efa069cbd1104e27c2039cbd3041a2f34069829b08de01ca0e4ca770391107e7a1870c864b023444341a9864a06a42df440f872a35921d4cbd5018e28f21c5c4c11bae320c3bd43318f1a1e8c5e7432d8b1a1a82195cc4303961a3a12ecbdd09ea0972155c0f518f2386a12ec16909c508f617d859b08f235b210fce2d0d7d07561d886a303971d347aa412f979a11cc22c4119979a029c01740b9979a017c21340a5958e000203fcbd117b219cc5b086210c32044203cc23d0a0a15aa00ac61304ba0c12000cbdd05f6150c03c848f0dfa005434c8001179a11e402c80a7121901e60008bdd091e0bec00a85430dfa1a643bb832b066202945e6847905363014017403f80b20db2000cbd517ba0bec24786fd002a1a642cd85430eee2f3423c8059014e00045e68965065a2e9443c8c0a80031e841b68069007e046407182a700f21da40008d0b04f617ca03ccba5128e2e3c20f871c802b126403f8bdd0b360ea45ea87a11756027c00a80e31ae22ebc0f78998802b02e45ee8bcd0556126403e80790b3611ac01481d50396027c2478b630a860bec3bb8a6f025e329401c840f043e017c2d889d7002a0f841818c69184a29cc171838b17a112661d48bd5017211ac0e5809f17ba151c39543a9817211ac04f8bdd05f60ea455183a700f235aa1d4c0b917ba150c247877705f61bf42e380290752147c25b8c25179a0a6c34e43a9839602e45ee89d708d6075404f8543091e1ddc17d888b035a35ac542807915460c0c61282e30c4e2f4205cc1cb0752273c53880b88753072c04f8bdd179a11e4395807d173e0d9c63a80e318990e266ed8b650449075604f801917ba123c2cd82fb08a615240ea8bdd0cf6070a0eac72b15c9072e04f8bdd0b360bec5ec867b179a11e462b81c392b62e7c63341238b82126428f4063979a049c4954027863627d4013854f15ae2b1c556806318c601940138bd508f203841f689c280c7153c17d83a700ca11e40b68123143a0db2013c027074a2e841c78bd907522b5c56383890b42327c5e840278a9e0bec1c78bd9074e0e8c0b8816d17a628741f087691066009c38a82a703aa072c03181c3031e2f3c46385aa83870a9c5d089b912922a046818bb10c521e543d48ae90586070c48a88d50d661eda38ac47900ca0bec0b383a7074605b43b4854f143a0db42558ac71a6e108403483ed15ae288a013c16d07c20e8c3b48ca7004e0a841d4817117a62b1c4198167071e019423c871514c22b5c51184aa824705b41f083a30ed228745ea8ca7004e0a8418583a5075205c45e9854f05f6019423c8123071e1c52091cad706b62b4c56388371b0e155c58c809d07f231ac091471597b227da2d4cbd501c20a842d442d98cfa0b62385ce6917a235a430d874f1d02375a384cbcf0a6a2fd2382cdfb17160422381cbd9071e2cf237ecbdd0a86139a37dcd9f13aa2bbc66146f980ca1fc22e8c8cf0ba11086032842084a3094402046f5952a2402367c6b519e91b1e3128a77131513262648c4509891b066978bdc8263275c09844cd899a2f622f8c95b163d04260848dfb0be230dc42e46bf9a6638d42f88c791c362172358cbd9123e2da43638662817b215c05e41d18c1a183c42f887103a11a9e306860f10be2ef40e845b996ee16e2019cd3300651a8e7b887088d2b3dc4385468f9ee21c7a335cf6f0e15195e64988768c9f324c7ad4637924221da30dcea11b71112e2258e788017112c005436586ca39da307c3651cf118361b2800a841f083c37a44c1841e1c12112c20f1ce9042608484c0838f049c112417f82fe071a2f2cc110fad174e37c8bce82df31cc0b745cb8b8632ba0a8c1510d2916fe2478afc8b171d9c5e844db98a628e224dc9470d9d11fe3d08c26879f0cb4589423597a6029c11a423193c608c21e4c31713090c6662c8bd4861f0e3c5c4428996c2))))) (q (q (q (ReplayFast.packedGroup 6 0x205e5e98805903e1d4c1928b61179e108c5ea80d517ba275c5308677179a20041508063060e0c9c3efcaab07c511de58784768a8b2f3c46787de864b2b1c5ee842317aa216c2a28aad01aa2f3419282a100c519e63968f4d1e6e38641b88e7f17a61d3c30685f7111a191455d9005158e404c667836510e221b43a38893113a22b43d4845f022a20ec813895d1952204c7c9867917d2125234acb610fd61a5440b86a890032f3423781c08ea72f3c2118bd5158e2f743a986428fcf0bcc61647d797b20e3c55047d593de09e23c0c6b517f51b4e35c8bfa84ff09fc5ea468f8eb22fe233cce1901e909fe13f8804852b265c14a45b785ba27d2058c0b10b6d18c61bd85950afa2e1a1d8c76b17a6207c5ee842317aa2f34063878100c6180c3f383b0834b2f3c2118bd5034a190a0e3cbcd16c22ab45ee81c708de2f4c0e0881f14c2288a2f3c81f17b22e7c2118bd513c62a545bd8d1d0d1e235c42b43b1979a018c1d883068b9322442e445c19f4e204c2dfc4b9091220da2c1c11508bd11fe5e786cf18e110fe4ae90271076224c644889d201220cc80b8630841f083c6b443ada05a20ea1d5c8010ff909464a48a4a83bb094449341d7889a2ecc21f41a188462f3433c8bcf17aa06842e0864283432b1c0d041a390fe1f520d0c42317aa2f3415081a1075615c41d687d6834327d42118bd5179a031c1508bdd0b1a21bc0ee8b610cf22f3c24885bf08fe2f742c685bf09222f345ea82a110de031c03181a303ae06842418089014609d42c183070256059c369447f9216154c2f3827711aa0a1410a82170aca04a427a89cb06060c2c55d835b1a5605742ea8bd3064e2cac23f83e28faf068413b412980c62f745e68129060e31040e087d71395075e5ee8bcd05f2272c0eb84f5183519ae335872c8a57310c39641dd958e217c2118bd5179a031c2e089af0aca15bc2b48217054214ac5ec8bdd0a8a2aec5ed80630b7e2ab426b88891179075e0eb81dd09c121be23d89c490bf108c5e6867910b72f3c32146c78d8e05042964841961e25e22e4c89d10810b665b78c7e825f2f6c29a82d881932f34064812e8847042c38a441b916e321418343f18b92106a1f7caad16790fa65e683f107d20fbc33b8aad084511463d4845090af2ab40318b3c90a3203c39d84890fc620da41ac8b1106921064df8840908f3d34446872c908b2ab40e34841915a32a43d4895d08a3117c8138450906f22b44ae88358f52409c22d8451907604521a6c4511f7a0d32251cfbb094520ce65b88ae904730fc45748159f5a3f02407cfab11291836306886e8017002c43747ef8c1a217a3f6c00b10bd1ea682b88408eef415c4224115a0ae0452162ca59058a296a07cc0f917b900360068930830704245dd407f98de01fa0bfc18302fd16ee2a085ba8857004421546cf831a1ea2259c77717b106ae35a81aa82af1494259415182ae0542264c9d90d9d11fe2648bda844b11fc5ea420f841e03d411247df8fbe2f3a1cec39d15691d4e2a287528fcf0fd438646d592921b5418441c7979a029c04781c68e1b2f742a7870c8dab14b44a64033806637ea356c6ad1f250d4629a8350892b3cdc36a416b841212540b547e58a4225821bfc52f06fd1f766418e251029185e31086168d43251c53b8a5d0d42317c2a4469597a62f3403180a70d291c864d28cbd1351198e5ec89d70cc5129e02e819e81272f742cd808f094e2f340498b590e42029c618805d00f6285411b47d788ce265a192cbcd05422f742a28bd90b8e0e3c22487e712ea23c434d83248b7716542dd47958ca614b23c9c6bb0f2a23123c0c47900ca30d2210c0a308411d9624180ca8ea7148c47543e3961e1bf21edcb0f155634d21e6cbd918820b4c1e683db07c6300a099cbcd013a04cc08e423185e608c23a3cf371e9a1cb43a3473586f20c1a07cc30705e603e237eca6d1b3d1b567a087988d5b06f432c469594f62ea2301c4211799072e7cf81ca8b9f11ac18b8d3e839720d40e58faa8b3b3e7c44a88911f5619347c481d4839719ac0e5869484671ab465182328b3336f439a8dba89331e845988cc688572f34053846f0ec90e6e2978b8685bf1e8430142a98a5a24a418442339012203a0dacf4d12da06d20f6c5c30735042e563810a838f2f34064849882cb1e0454c410b8f26042c4f68164821727d45d088270f4216645498bdd038e13fc2cd8bcd014e256c35f8c5705f205c42ac8bfd021628520e3cbd903da2f343b68795174213fc41388c10dfa015c23780a705522aec5ed8bdd0b3605c43c98ad70c4a2c3c4a4816511b2154416f8bb5038e08ca170ca150eb907b60f689f4847f0b84215859d0b9e1d4a0f6c4ff179a029c1548bd917ba209c56b808f03da2ea423488c30eda25dc064823f093107b63c981ec82cb05941ad469b97ba12544fc46178e6a2b9a2c5c7a106c113362b0830285bf2d845d088271796237c5698ad50f2a230c44c897710a21b541ad869b0c2e0dda0f6cbcd15762f6c5e58ad315aa2b5c461882717422f645b086730eda07b416f858b02ca13344ee86d5193e19c642c89768b1715645ec8b61179e230c5ee8827074a275c2c6870f12ee22140c48c710b150b7e461882705be19c436a885112ed1ede6f088e88cb33d0c32c47a98502012445247a3871e11bc6ae4797979e) (q (ReplayFast.packedGroup 6 0x166c2118bd5053200ac140818d178625fc5cf809081e3108c5ea80d5100200745ee859b08462f5414c802b050206345e1897f173e04ac5b0809195ae2b4c0478b31116e03c404887ea81e3006c07881c4825711241c7801d17ba166c2118bd5053200ac140818d17862b5c047812b005600742118bd5031a1644640412b80361e5c078c699007a272c50a40918f6a1ec469586a8803b2b1c4fa80f117ba108c5ea801d18c6059c56b812a803b2e7c0d08bd3003a207c037c5a115c500865e682a11a0900764fa8b9f17b203c45ee854f03422f4c40f842317aa00ac140818d05f62b5c55d8aad0a7200842118bd5003a0242010c54900de108c5ea802080df1a64183870d0fc230b434d837906f616842bf857d06aa0d5c1ae829111ae2c742b08b1b19221a5c18183ff00de09e2078cac708462f5414480f115762f6c4a489d714da2b5c68e8d4517a62f745b0881f14c219dc2118bd500560634140801b1002071c63888b71686056c38240f193ea06845cf8f8b17b22f4c3a78e7f0512386c1b8860d20262f747a684231d5a13dc396864d04da3cdc2fb888d0c8a05947e38abb200a05c40b289e301e105c67cf8891113a22b407a860f10e221b43a389bf19522574813877708be04543668aaf20123224192416595ae2f4c14481a1173e00ac5ec81a9157640142118bd517ba0a148168f8b0e5a3d343a78e7f1c360dc43068ead04da3cdc2fb888d0c8a193427b9013067a2f4c14481a1173e256c0158bd903522aec5ee842317aa0634140801b08921f5c34c8285205a0e3c13684f71f16386c809881f1d5a2dec4f1817111ae2b4c56a86f30b6a16f421788f70e060fbc4aa84cb0f2e05941938189167214fc58882e3009622146f3898d149226dc2968d1f060a199467387d10326255c73482fd146a08bc33a834709a50cf67cf889101ea183c438886d0e8e26fc24488ad0f52117c08a883b204e257425c83259f4e060a136cbd917ba06a42b0802b0512108c5ea818d0092115c1a8824f04da0e542078c61165909b6140818d009207145ec826d1b52115c367801b17ba1e5c59e8aa107a60e04258857b1b5a11fa117c72d1e9a0dc40e8888d0c8a183c438886d0e8e203c5cf8abb200a256c739880b092a3e4c7d38815091222b43d4845f022a20ec813895d09722a1c11741c18d7e0702144c28905b7256c5cf878b037e0b5e345835a85132f740d4842317aa00ac55d8bdb0c860a162e385ac84ff093c5d941a9835209de56a80f10b3e29aa0d4c43b02e106967cf864d0b9105c6211802b13fe2f320b6d01317ba2f6c80284f7106d00ae56b802a829311c42de84fc812725b4295402b93ea2b1c2118bd517ba00ac3b5854f17a62ab440f809316c2275c530812b8cee0242049c02b17ba153c556842317aa024c010c0210121024e0158bd917ba153c55682fb0a72108c5ea8093179a0244063801d0cee0b6c34685a90c6230b2049cbdd0056153c556842317aa34745e68091054219dc1d883ed0c0502465e680c709ae16a203cc66d06b500ae049802b13ae03c2015c95b17ba2e7c0d28bcf08462f5401580790532023c2cd8171127e2b4c56a816d13da167c354830b161e15445e68aad0b4a28bc06380a709ae13c450a812b02921f5203cc02b17b219347c580931e9a2f7427b90131f8e38641b884231d5a2f545e98e7f0e9e18340488f370e5a17dc44686451576401407889e31f3e22445e68da7113a031c08488ad0c1e21c4436874700f2060e7c984950253202c5dd409197b22e7c5e7842317aa16dc0b68c9113da27ac354835b06162f6422b8aa112b62f745878551179a2ab406382a100c61a642a4830705ae1a6c1798313011a0cf4266407988462f545e682a117b219344ad8bdd09ee404c0d08b9f1f8e204c654895d204e1ddc22f811510761b348168aaf0a1a40246448fa71f3e0fa42f3402b834a108c5ea802b03de207c683827680572f640d2802b08462f5414c82770412347413f827300f100ae5ec864d1f16024c7a68bdd09ee404c7e38e1906e206842118ead17aa2f4c73f874f0c1a00ac79b872d0bee2234322816d13c63e7c44881831576401444e8da7115a0424734860f1ce63624405886d092a06d47c989bf1f4e32a40484079850a2f742cd8171127e021c0478299179a029c437812b0252040c03c89ee830706847e384231d5a40b4734867882db024c078c95b1a890246644895d010740248138aaf0eee1b3408a8cac80572f640498b9f034a38645e784230b6e020c0158c9113da27ac3548abb17b2115c550895b17ba2f545878551179a2ab406382a10752018c46a8699060e152416b82f306260d0c6e6402b9f16068401584231d5a0dc4734836510e221b4423864517b219345e98b1d1f3e224422b8bdd09ee404c7e38bd514c2347455d8677200a22745e68da70542060c031880b036a26fc654895d106a40b40d48c311542070420783e702d9020e0d28bd90b6e115c1448b5f0afe108c5ea8d1d17b202440468bdd17aa2f3415083a904ee018c0788699030a131402e80830606103c1e689ca81272b1c23b8bdd064a2f3c402809303de1d745e64093973e023c5ee842317aa0a6406a8ad30126211459c86948db740b441a4477864a1d4c5e7894903422d845878bd3102e158c56589dd0c3a251436d847719e1) (ReplayFast.packedGroup 6 0x83a00ac0d117a2018c41388c3002a01cc11c8a67104e2aec2c78bdb09220cc46d58a0f17b22d844a9423997ba2ccc497875b0c162d1c14f4073863601ca00ac31b04722f44031801515760ba45ed433184f6209c461842d12921e845a3850f06b62f2c16f88bb03da12cc581820717b10ba64a48a870a1e2e0c1c581ed17a508e618d806317a201ce2c68adf0a1e2e0c03940e99f260ba2031c31b00c62f542e18bd1069a2f3c20788cf0b122f6c0f68bd90ce62a044eb8b6101d2337c5db8693179a267c11c833107be174c68c8b58869b11fc031c31b069a2f445e9881f17aa170c1ab8ad300c621fc1e98b7b19e6223c10982a717da1a2413a8bcf0f0a12621e9c327094a207c2e183a5019616342938bd90afe19cc4eb8941179e066c1e9406386ae00545e88bd50b86018c1f480cb0871126646a83de88e32f4c3418881042510e65e7862517a2233c00a8bd9071619cc54089d716c21a4466f89b70c6a2edc39989470bde280c59b871687d32f4c5ea8b7b103e170c5988bed127a1bd21c5cbd91502100a031cbd1069a0d5c1c58bd3103e2f542e180cb0a4e2f642bf86731502275c5db82c107d22f3c03186d487d3170c0658bd913ae2a044fd85270afe16341d284a50336149433f83d397b219cc54082c113f62edc40f8ac7009e2f34070846f0c66359c674800301f10e2e5ea85c30196198a1abcbd117a6207c5ed8755069a2f445ed8bd5081e066c5af8bd3103e170c5e680e10c660504325434d86362f442c48bcf17aa170c5e98bed103e2b1c1a68b4b12490d3600a8abb17b62f447568589179e0d5c7168e1b06022f542e18bd31b4e0e244058ccd0122183c438886d200a39fc06589490e9e2f647c486731502275c5b082c10dca0d345438502869b12547c9901309ee3cdc7a08f4d1982386c816872d1b22333430685f7111a310c71685c31f3e16740e58fa7091239a445682ab1b321574156895d204e29ac082835b155e194c804824906990d5e1ab8bd50b8633ac5e6435797aa16245e7818d0ad62f32174c3d319523e7c326838a8483207c3aa8bda83d73e7c32681ea822339cc5e68ceb0121005600a8bd107d2275c23889f506ae230c2558499158e2f744138b6113ae1adc4618a810ce61c4c0f68531122a1e845e6860701a604444a9807f036e0ba437b88a90d6610e412044ab8d7635ca120c2410ff512661d28bcd17c60c6a00ac3e915022f443398499179e233c00a449981a211c423fc0bf179911de5ab812288e32f4427f83e917a211c41a8cbcf119e2a04339801586a226f400a447197aa2f4c5e8881f07d22a04339847116f62b4c06885c317da223c49e8ce106b60d3c35c88290a020c2448d874c88e30fa44eb8ae517aa2f445b08bd3150219cc5638bdd0b1a0bec4a889f5092233f468789131896170c6a080cb058227ec5a188b30aae000c0208bed11fd00565e781750c4a2c3c00a445782fe1b92228ce250dca001420d43af832a0eba1c4cd9101220e246ed8dbd1b76320c398877a887f2f3c3128a5f108107ce5e9866f110207ca211c6211276241445344218f162312207c5d1179d0fee33485e887d30fa4068c95101a10fa65ec83e917aa170c55d8bdb07df032c18d43ed979a0284045802f1ae90fa65ec8bd107d22f445ec8567158e2f7455d8bdb07da07b428743ed97b22f442b38abb158e2f745ed8bd30742170c06543e987262b1c5ee8bcd17c613fa1f3c1e30c2e0c221e9c64d10250f36329864a87633894097417b979a11bc0bd8c1f09550ea65698bcd061601741ad85eb138602a4264417b979a11bc387807505f21da2026c04d0389052e5e788c70f2504260848e731b223a246b4861b02f6052a1c5cfa7087d0e065e682a101b210821bdc0dd01710d761b287ee86af1aec704432586ea0c921aac30d169d04e609c818486a31ad4668422f9f3e3e4c0e5822e869711cc17d8d60868f03843144343854e16aa19ec72f0bfd0aae7168bcf1c360c041554325808e0d420d0c7a116062c9455340e581ca039c0d0430592921262155cdd716ca059a14cc46f09150a4632c8f9285131c6c3f8428596621e2c661426d814e1c6c43588650bb908be7d385be8453256c54a8ce10da60d6a0e3c95b173e29c44eb8cd483832f3414d80e11aa903c680990050e7e20544288f9f0e8a03c20d4c52d0f7e0c220d0c2d102dd064e71281bc81072f6c80284f70105059e6c881671bad06061cb8c7b0fb505c61c785c70d4505ae60286a082cf27f4260838b03021b920b2c83308a1052e37284c0826306fc1ad412b872e1a82078c89301e104361998bbe81e3122425c816c81a32d446a2409f94d60d6a048cccd0555023e3f3830680c72204114834a80572dec078401b803627d200ec44b1779006e563895b173e108c5ea801b13ae34745e681c1003a02442118bd500560a040c68ad70532018c5cf8bdd0b3609e434c89cb142a1f4c098401b80362f64205802b08462f5400e809f010e2f742cd816b01222e7c095814b01a22f34092863c8037108c5ea801d17b2021c5ee859b005605ac140818d15ae023c45b801b08462f5400e8bdd0532166c598895b179a031c49680c08037006c0e28699007a04320a5c303081e0fea095c9e302950246563842317aa0354048880081e327445aa409181e22f645b0801d17ba))) (q (q (ReplayFast.packedGroup 6 0x230c5d286bb17a6162a088cabb17b62f645ea811102332f4400a8c3914ee25445638bcd17ba11cc0708b6b07322f3c21f8a150c4a233c02f850507b104465ea8abb17b62f44563817b16d62f72052c2a70526040c2f2407b9f3e12d200ac015022202945d08bd11186209c53b86bb12a2042c56387a1112e145455d8bdd1b662f4c03d8bcd17b60a9c2cd8cd318f6156408c85e1174608c4183410b92a21aec53b842d104e230c5d089e314ca2a5c54681a10f4236cc46e83f080f7042c5e6846f17422b1c5ee87a1104e2f4c053859b060a09ec3218b3117b62f2c287835b179e055c6fb80e1046e0a6c5ac82351a2e241c38d830d0cd22f240f18bd900f605cc3fb8199004a2d843738bf4814b04445e8851517a204445d286bb014a2f344138d7f14ee2f4c4a387150eda09ec3b38bd902d62b445ee40a582222f4428a81110d762e941108bd1104e35fc5ed855914ee2f4c05281110e290296052894715922f34237871b08d22f340858bd3046e2f745998242844304441108ba514ee251c13d89b284432f3408886bb002a2e945e888c3104e2d7c3318ac3048e1d2455b8ac506c22f74110879f0f3611bc1c7859f0356194c3348b55173602a40bb84a9119a1f6c42783090a5a103456e833c848f1aec5d288271afe198c5e98b850e2a11bc1c780a70d56091a19ecad90f7105967ca8f9f03aa26fc0b242a9912217020b2c2ad0e761cfc25d8164848f2f4c237829b03822e8c4d6424388de038414d81e3071e04740e086170b720aa419389e10a921ebc12341e383c6047211bc59b01c22e8c6bc417d814e166c11b41099d02364470d80f51ce63a245e98bcf1ad23054084819d02fa090a088c11117a105962518e11173e0592088c11119fa2e7c2c0433188422f3a05bcbd316f6207c5ea831513c629dc5cf8951085a3514569835b08f22994070834f0c322a5c54684fb105218fc198888f10fe02da198c47117a60c245708b03066102de05b82128663270450d821282232e7c08842c99a7a05ba0c9cda7179a0dcc0c941bf85e62cd46718c5682232b1c0888bcf036329dc467862507f61e241ad411182222f742cd81b1179a029c5ea829b128e35bc5358b31126e2b541ad859f037e1afc0e08ca5086e0f44355871b00e20bf43908307064e1e545d141b1836207ce1078bce83632b1c0888bdd12a206c45ee8111179a17646c741b1979a21e46a24111822205ee5e7833f0c4a233c5e9881f14ee254421f878b0cde07cc2a286f716e22dd419e414194ee2f644fd814082232b1c08841539f12198c802822e8283348c5a14111928e2e7c5358131002a2f4c0a982c917aa27d45e681b10c9a3e7c7568f371cfe3644666874f0c1a17dc3968f4d111a29ac1988f8b0c8a22445988da72026251c53b85c702f633ac0a08091200a39a430781111b12202c4368f41092a33040e58f9309123e9c0f5895d05d2128c39d855d1b321cdc1558dbd1b7616643c58a5f0ffe1b82198cb9f17aa066c40f89d715c60d6c08786e30356171c3198670836329ac5988b9f17aa066c40f8a7717b2105c33989d716c20d6c087891b15f61b8c35a85c702f633ac0d8863319d10b265638bd512a22e7c0a989f517ba2dac04f417b97aa171c5f641539d5a3cdc73f8ccd17a61d3c30685f71f3e27d400a902d173e2aec802820f1c3603d4307887110da18dc5638bdd20260b2427b8f4d0e5a3304621833112a200545cf8bd3158e0b245e68a6b15aa167c35f835b0cd2361432981bf0e5a3ab479b8e7f1b2233343a7860d0bee083c70d80f50c1e21c443686371e9a33046218da715ae35bc4fa8bdd09ee404c55d9005205a207c7cf8a7717aa2d8414c8a6105c6246c5a1824906ae2f3456b8bdd02a60a841d48aad02f61dfa1abce2d06020e244058f41092a16740e58489115a1ea422f81151076409c4ae82ad0aba0d7c6418e250dca1a64193836286632f647c5864d0e8e22444df8489115a1ea422f81151076409c4ae81eb03050b265e68ead1e6e39fc6668bd30e9e18342fb8015041e386c07a860f10e221b431b8b9f157640148168f9f13ea2f7480982c9179a2f7400a8951173e2f4c40f89f517aa054c198806502a6153c23c82fb12a22e7c40f8bd513ae2d845718a611a8a372c1c0802701c2287458a88250b510cc65ec838b013f06fc04f42c989ee0b247168bd91f160c0432686451122369c1c4880b1e8207544df8489115a1ea422f81151076409c4ae81eb1f2639a4198420f92a229dc46786250f162c3c52f835702fe1ae410742c985f610b44a88b9f103e29dc33989d716c22b8c5308d4505922f54070881f061a06ac6c28b9517de0f441608c730c662072164c35b0c321ae44de86ff1222232c16485ed16062c945a7438b8702009c66c8a1d015206ac64a435794ee233c1a6c62507f60d6a1a0c359011d09765e6847305f6166c0e080a704ba0312198c84d1b32190c15541a597ba404c27b81a485d32f7480984f7115a020a0a0c40f17aa066c5e9881f16be2c1c5e680e10c66050436b8340853f0e640b7416b928e29dc63d8397014e0a6c2cd8d4f1a7a2e8c0b540e397aa038c6864283872a2baa110ca770c42088421142398712202a110c3fb0c25083e110893b061100565cf80148367366444f81b280e7111c1418aa880c71d0c3b0889f1c36) (ReplayFast.packedGroup 6 0x2f540c6894917a210b400a81ef00da2d843398a8113ae2e7c56a89e90dc62f34569828d16ea0a845328273159e094c3e58757151e362c0db8a01172627044bd89c880db09dc03680db94d62e7c2c08b8c8173278c18a8b9f06b61ae40e4406d97aa2f345ec802f179e00540368c39157602de5ed80a708de03841c78029116a070456b8ac717ba36043ed8d590d320ee41db815b098901de6d382ab1c5a386c5e78d91044216640d9406d80da40b455d900517b600847c58ead005e386c07a8ccd0c1e16c443687470e5a3d3479b87ef0bee22343228bd90c9a3e7c5e88ac717ba404c27b82a9030501b655d8bdb005e2f3c2928bd503362f643268f9f1f1600843968f4d1d5a3cdc6c88ccd1c3603d430787ef0bee223432288910b6221b43a389bf200a12245e88bd30e9e39fc5e6846f071e00545638da717ba404c6c08333091e1a047348e73101612547c981eb1f4e257417484a30e7615746cc82ab09821d046dd8e25066a10945fb806d15fd00be5e881b080430084017835117a1008603b8bd10042230c00a81ef0d762eac3b84077804227d400a825717a200bc0f7851517a6017c50a8dbf08d22b5c58b405f86f62f32010cbd5002a00840178bd100be08345b081ef13a227a45bb8bdd1b7e082c3398951173e2aec5698ad517b60a344818a07142e3684264829f00cf0c2c1ad405f802a2f54010820b041207bc5e8802f041a36fc50e8b6118722a044eb8ad715762b1c4f48bdb17ba00042d0820f18ee017c4fd825b00c2066407380550aae182202fcbdd00be08c2010cbd117a6019c0108951062a2b541ad8ad3051a1e941f54067804200bc5e88bd5002a2f4c64d89cf17a619cc54081ef060a2d8448c8da11142284410940218636008403380d080d300541234067958e2f5400a81ef17a200bc01089d716c215bc235858d05f60e941fb80a9065a25c410a8217150213245e680e105de2c240a0841d095e1d2c07c806598e60152010c02f1b7e2b1c01040278466199c47087f880430084013405b8c4a233c587878b02fd009e5e88bd3085a00540f7802f12a22e7c4eb8ae315a62b544ed8b75051a240c5988a6b13422a3c1ad83dd0cc2218443387f10fe62bcc404891680432f545e680e1002a07bc5e8802f17a627d42358b6105f606342a783810542019401380210b52016c2da85bd026a1a6c06d836d00d2106c07580ef162a27a44ef8ad706b62b34541405b97aa2f34070802100ca0a842a7818d03e2369c00a81ef17a200bc5e989f516d613dc5b08f9f1d5a3cdc73f8d91199a1d3c30685f70ce62b3c734897704a60d9444284510c8621c40c480331c3621b41358e73098218dc4058d991e822134327832b11222f34809902d00b6054a017cbd102160054017826903de1e8418c402f97a207cc0178243002a042c5ea826500ce2aec5ed8ac717ba082c5ec829f04aa02e2033c0b7005f2f440f98ac7005e2f645ee823d1799017e5ee82fb0b36082c104826104ca16d41c7846b0cf60a7c50e8cdd1096119402a84090446087403b869909c6056c4dd8750805f2b1c7c58ead1e6e333403380910c1e1fbc2fb85b110da18dc3228e2d021600545ea8c3b173e04448168bd917a2044c5ee8bd9021600545ea8265173e27d45e6838f08d636041cc82fb04aa2f4453b895114d62b5c5698ad506b60a3418686691b0a060408b802f06d2101c02f88190605044e7e38abb041e27d48028e1b034a0c046d3823903a9019e5638067026e27d2033c0b7158e3ab479b8e7f199a2f445e9874f0c1a17dc085801517aa30ec5cf8111205a3e2c5ec806717ba153c5ec810b002a2f541328bd103de16d42de838f08d62aec5ed8bcd1b0218e409a869b0715019e7e38abb041e27d48028e1b01ea183c2d8886d0c6e19140d281d502510136033804c8217044c3d08bd1002a07bc0858175041a0c62085cbcd022604445e88bd9158e2f740ba810b047905d65bc811382262f3c5e888cf02ea29dc4a88331193a0ad4146423797b6255434c8b111312132a089cbd917aa044c11b8bd1002a0c161068bd3062a0344177c393042a085c4b88c94846f044c11b80d0848f26d4587876117a200546c889b513261894467878b14be115c0194237802a2f640898bd5179a085c55d8bdb0942120c070897118e61e442e5831b17b615e41c9858d19ba35042488699076e132a089cbd102262f34107823704862f3c5ea801502262f641058bcd13ea2b1c5ee8c3901c202e414f424393c6388a11bcbd9047a0c6a118c07308d60e3c104820b143a30e41cc829f0b3619ec17d881118e6015462b8b2705de3454232869904460874204815b0f1e07dc6ff4113822602de5e68bd317a20c5468880b682272f440bd8277179a11ac5ec838f17aa27d4039864d1f3e3ab479b8e7f1b2233345e88bd30e9e18342fb8111205a3e2c00a81ef173e2aec563820f200a2f748098e1b09ee360417d80f50c1e16c443686370c8a22446d3805b1c5a0c04535838915ae0d6c405866913da194c2d38f411b0a1dec5ca864f045e1f141ff85a1022616541af88d71465016e5ee8bd501c201cc0f7818d054201941c5854f08c6021434d805b08e9088670d8da71b2238b415581931c29078e0548cda8223044413b41199f3e19344df411195762f6c5ec8bd10222225c08c8bd102d7)) (q (ReplayFast.packedGroup 6 0x166c0028523063e315c17e80b700c7404c5ee8bdb09ee40140028bcd17b205c47e3864d1f3e3e2c6c88ccd06ca03d405e807d1b1221b44238645112222744568e73091e1eec7a680df01ba067c2538307090e38b41888c830602018c0da8119195225740418c870cb206f44fe852c816f28540b780d9072a06bc1f640718e9e33340028bdd17b22f3455d8e6906ba0d945ed848f09ee401475681711f8e01f47a6864d1f163e7c8098e7f10e221b424e88470c8a224444e88ad00e202be0028bcd17b202560b882da80e32f3c70d87bb01ea39cc40581b5023232a44ad895d0106321c32c8d99012a01c435f89eb13da0d3c1ad8d8280e3364473f89fd1bae0c0471682a117ba2f6c24787bb000a0b742dd8da70982320c712812f060e15242be8070813f256c5988c570e360bf44d18c5f1abe047204acd910e7a13046d34093919e1bac334884880fb2e7c5ee8bd9179a01f45e8823d09fd01fe5ed85350d0101f65ee8abb17b600145ec807d179a2b5c03f8bcf0a6a1a0403d82dd08f20bec222838f062e0c946c085490d3236d203fc78b11b62c3a03ecbd9179a00145ea817100f7256c04f407197ba0bcc6de8dbb027604f427c86750626161c1c18d7a80db3d34049406983d21bc40c4405785c22f4a012cc87010500565e68057027100465e98e7f0e9e0eca002c0110e2a00440a58ac7000a00445e888c3002a07bc0348bd1004a225a034cbd90ce62d84129402597ba0014193801117a200541338257179a29dc0b5859b1af2029c35d8ba5025500165e8889706362f44008805d17a61e845d08b3115762f6c0ab894904f604c45e88011179a029c00a820b04122aec5ed8b310f42252412b8263049a099c0f7846f16b20bac559802514ee2a4c45483e7000a26c452f8487015e0bf403e833880bb2e8446186bb0b15004606d8010805f2e7c114402192920f6a008cb9f158e004401789d717a22d843398a81004225245ee80150ae215a45ea820d17a6085410b8c3b03de0d443718bcd0d7e071c5358b4b06b6194c6c28bc709160fdc0cc891b05fa207459f88d500821a3c184402f97b200847568bd1002a2f54008820d199a39a41b2887110da3e2c3a381191f3e1cb47a68f3706ba17dc4468cc118861934448802f129240b48098bdd17a61d3c73f8215042e30ec5e68643157635bc53589b517b640146d38b5106b6125427b84890d7e19a47c988ad1b0a3e9c0f58bc712ba409c0828aaf2012128c39d855d1b320aac02e89c2805f2f7400a801117aa08345e98bd1179a369c53b817b14d601b4017867316c2275c068852517aa066c10a8217110e01c423b402f97ba13dc79b80211e9a3ab45e8801517aa00441068d91199a39a41b2887110da330453b894900d23d0424a81cb0e5a0d742fb888d188616740178e1b14d605ec809856f0aca3e7c5e9874f1cfe30ec5ec8f8b1f2607ac25d88ad00e23f1c55d8c87200a1eec70890090fba409c55784c10d9a3664157855d08b601ec08d40718a4a2f540cd8217042a15bc2b885690aca30ec0f7888701c211bc19980730246118c6be84830a76150404a8e0312aa02a40d586a480db29ac5ed8241079a2122008c0db0021013e146858080232e7c00a8bd103de01b45b0801113ae3192008cbd5016e01b40088bdd002a2f446df89f51292166c1058b6104c2092c1328255085e0d4421b8bcd03820bac5ac8be100e20b24053804f05e6009403f8307016a0712027cbd10ce62a0400a81ef119e013c66f40b780da004400a8bd504ca09545e98ac717ba01fe0e38bd116c219cc540801503de275c535842f086e2b545308bcd15a60d6c14686611b0a122c6528cef0d56246c0388617151101b6008801517aa0984125826504aa3ab45ec8f8b00da02dc104820b1cd22b1c0108ccd06ca190c70d80f51b1221b43a38b9f157640145ed864d1f3e1cb47a68f3706ba17dc4468645112240b45e88bdd202601fc0d284f71d023f1c5e68da701de042403b84950aba059205bc02100da2f447c58bd9002200545ea82610496099412a8ead0e5a3d3479b8ccd17a639fc3a7860d0bee223432286431c3603d430785b110da1d1c563807f804225245cf8abb200a2f6c3218bcf166240b45e88bdd034a3f1c1c7842f14ee29ac5e68ad315aa0d6c14686690ca636146528cef022e1f6c30b863f0a920c9c0ad83090a5a1af415b872080db00445ea85c704ed00460368011152a251c5cf8a6b0f020d6a027c9411a3100465e8806d16c219cc540801503de25240278ac717aa00540088bd100da30e46df8bcd01c22aec23780a7041608245408bdd15660c2c48789d706b602dc03f83fa809f2f3c4678cdf14be09446d14011958e00843968f4d1d5a3cdc66680110c86386c07a860f0fde17dc44685b110da33046218bd117a61d3c73f8da7205a3e7c55d90051cd239cc4058f41092a16740e5848901ce05b4155839f055900465e8801500da36fc5b0867317aa042c104820b179a275c18d846f014e221c540829915660b8c48f8011009e2f6c24781968217042c00a81ef17a201b45e98949085a2d8454089d7173e29ac4f48afb13b62b545698af506b62dd4146891d0cc22994433886117262a3c40483f2821700540368dbf17aa042c104820b110e0642085c0e717a503be5e6842b08de03ae0538ab281cf) (ReplayFast.packedGroup 6 0x19cc5388b61173e2cc40238bcf0f1632345a9850a808f2f5410680bf01c610a201fcbd10077209c234402b9c7e39040fe8202804b281c50585fa801f2e7c007401d96c2207c015400f95aa2b4c027800e802b320c1d840118536017c02b400f802a071c5cf800f179e00945e888cf0f1600545b08a710f12236c1ad83fb0f8e34aa007cb9f15762f4400788c3002a209c3d0801116c200744eb8ad5193e2f2c45d88ed12a6034c11f8976801f02545ea8ead179a39a4007801d97a2009401d8014801f00145ee801100c60244716801d10da2f4c14d80a71a9e003c7a68e811ce63a2455d8bd11c360c0460a896d199a1a9c423806d08de2f6c072859b0a6a00545b0867309ee4014012902d1f3e404c5388d8d15ae070403b867f1e861e646bc89591f121eac448822f0cba10dc2b9403b8f1201c41ad400f801e0d2a008cbd10a2a2e7c0128bd1103e00545b08673012a2d544ed801102ba1b1436588cb11a6214c42a885915aa2b4c5988a7112b60a346f283b506b60d3c5a782cb0c761ff2008c07d1c3636440348e2d06022f740028abb17b614d4012815f002a2f445b0881f012a298456b8ead199a03d43078e691b1221b473980bd179a11bc3a7822505a219cc27b9005205a3e7c8098a711b1a369c33f806100220e3c21a83a7086e3e243d582c118e633dc01d8d690cae19140418f4d036a027c54f8c830159004655d800517b614d426384c3004a00540308bdd0cfe369c70d8d9106022f445b0881f14c23ab466680f50c1e39a46c4886d1ce602f41128bcd01c211bc3a782d10ce613dc816801108de2f7417d83171a82142401f855680233d34423801108de2f6c22283bf1aba15f41c38093145216f423640119f121eac16086451ace33dc39683070076000c71280470382064c6b48ce9002219640da88d51f2a014c0dd80f118e609640518120815b1ab4154409f860e014c0018c2881070bec6fa836f007e0c1a034c01515762f445b08bdd103e01f41128bcd01c211bc0028bdb0a6a19cc150818d00d2020c56a8ad314e20a3409980fa812b275c00a409388de2f6c29a82d1088a1a046c082dd068a0c1c2618047077e0a0c1c38c7303fe1c22041c15f08a901f60128bd1103e00545b086730f161f2446d4071919e1e2c53888db0f9e0fea031cbd30536029c6a7859b08de1d740c7814680af11bc5e980a70536353c6b04025804a0d9a019c2fb08d61ef2012c015021e009400a8bdd17a229c44eb89fb000a0c842e38abb17b6127c56a8ad305a22bc4146819b177e33ec5e7830d1a4d00960128bcd000a00540b8810e804b2f545d086bb1b8e2f4200acb9f17a2225c5e68bd917ba009400a8abb17b615644ad8b8305be2b5c5e98b110b36029c14d80631af201ea00acbcd002a11bc03d401597ba2f3403e8025002a2aec5e9803310b50056756807d179a2f7440f8abb002a015c5e7807112b61e2456a859f0d7d01c60128bdd179a01f440f801500ae2f3c3c580a71662020c5ee80150b362f645e680a718ae0bf403e881f00ae2f3c59880e112b61c6c4d180708107256c3c488db15a62b546b786f90b3e0d6c586828d0e36279416281ab1536218c43483ab0e3101c6467878914860d3202bcb31006611f44ad8ad315aa1afc14689ed0b3e2d1463d834f0c7613ec3178d31134e1bbc37482b919d100ce002807b0b362f640538c5705fa2f6c29a829b16620e3c070895b0e36268c62f8ad71ac500563a7881f00e201ec5ec864d1f3e3e2c6c88ccd17ba0014734836510e239fc306886d093a01f44238645112200542d08bdb0a6a13dc8028025205a3d345e690130c86386c07a8e73101606d408c848915ae2b5445687a908be045441d902712ba07ac7c986591b3229ac2cf8da711ae13047128724802b2f3403d846f17b22f740028bdb0a6a0b745e6838f1b02005456b867e802b2f345ec8bdd071e2cd40fc807d004a03843268f9f1f1636446668e6906ca21c473f860d10da1274423864511222f6c27b9005205a3d3480987a31c4a369c0198e73101606d408c848915a62b54456828d0f52117c08a883b204e25740f58f930cb2366439b84c10542005402b4071804a216a02bce1b189d009603e8bcd17b22f74002802500ae1454012405797a6166c053829b00ae2aec002852917b60b7462a831f17a6029c14d8d4f180a05c4038847d042101c64ad8bd30536355c6488c0a80af2f3c3c48057104e024a02bcbdb0a46123c031800502e21e245e980a70b36256c0df805708fa196c1ad406397a605a405680b10459015e5e9859b014e315c18f829b1a9e301404f8d57046a08b41ca826304d2137c34e4025800a2f645e68171015e2f345ec8bdd00e22f4c2cd80a7000a05c403e895b037e2cc47408ccd157639a41b28bdb09ee40147568fc7063e3d343268f8b1f3e404c6d38025000a0252012ce1b021203d40418d89017a338c436865700c606d432280570232224403b8ca9091219644ae88ad004902be5e782da80e32aec5ec8bdd17b6123c0578bcf0336386c5e680710536029c2cd881f000a39a429182dd1d5a0c7c598895b037e369c041846708f6338c0318a1502de37dc6cb8cb901b216cc1a4827911aa09f414a406397b22f745ed848f0f76166c5e6800501be346c03140839b4e2f645ee8bdb091e1eec5e6829b014e)))) (q (q (q (ReplayFast.packedGroup 6 0x27e5ec89d704ee03545e680d70baa29b411383e280c72f3c3218bcf021209dc08b8321023609dc08b83211e6e3d3400d8e2d179e38641b88c790896042408a88710e9e25946d3810b1192330442e80bf0e461cb44468b0f1cfe207c8098b310ec2193455d8b9f021a2b548028f9f15a601cc06c8ead017a39a45528dd70e3e36644df855d0912027c0f58fa712ba018c251873b1f16233c5b086c682372f645b0881f0fbd045e084827701aa2f34237882f17b22d8440f89d7179e006c3c58b3119862be457a8aab17b229b45b08bcf139a06a4160861d00f1045640f801b166209dc06a810717b22d845e6846f13ae09b44f4410992b62f3c0518bd3020e2f645b08b3104ee03545e685d508de275c053871b161e29b411389cd0a5a20f44d4410784ee039e1878bcc81a3404c5ee8bdb200a13dc06840d991ce30bc46f40a3979e028c32140d192ba1b6a051cbdd179e03440848bd304ee222c00d8b310f160434051851d089203645e640a397b22f345b0810714da275c237810f0aee0be43ed80a3177d03460848b0f17ba166c2898519035a09dc55d8bdb01ce04445ec811316c229b44eb86fd044e0c445e6882701a1042613b81091799043640f810c822725245438bd914da100a088cbdd09ea13a2072c0e50c3d043e5ec8b61103e22042bb823b162a084a086cb7b08e21bd2085ce2d1c3221741b88bcf0ec22f7c73486c08213113419080d8817b38b470c885d1d5a0dc45e7876117be39a405e410794da251c37d40e7810e043206cc5c7111622d2022cbdd179a11e468080a701361cac2cd8c7701ea0c1c06c80ec80431e2c5e6847917ba000424782fb17a6207c5308af716ba039c690817309e60084022830680f72f7480984f700f504160ee804081bf2cc44af8c99117d033604680cd020e0402063cb0f01be020202fcbcd17a6164c106805f09aa031a071ce7f1b5d02060718bd8808b01141ba8059024e0204324880681f7304c3ba40f385fa121a070cbcd053611e426b892281b3254459880c0818f2f3406380f3179900860708bcc8027008406c87b5002503965e786231006266c07240f598ee155a078c127024a2552072c0e5179d03be60c81e3030903a60168c1881bb2f4c3ac80dd1a39039e5ee85430e4d0396311878281c729b42f940e194ea0d0c5f540d9957a0a9c06c40df89022f3a06ec87f050e2fe206cc18b1799034e4eb8cb481a30a6c05380e104de1dfa062cd99015902fe22587ec8107020c22540bd8d821c2a05bc8e10a3502ce5ea83af0ad90016563800480bf0a6c02f40b180e61cb2057cb6113ba158a056c41f097d01ee4ae882300f501f67a6829080f701ec03e8582813f01b43964005800a2f3204ac04106121d6443d40938a960a740a44083843e34cc12f407da04e0eb203dd02d0f5101de322880e80e7310c44840719bb61ce2036cdef1f2901a6097823680cf09745ee406385d22f6a02ec8e717d9004e0d18bd0801b004c0064057973a01c2023c5b500e500ee1048df6805f20b40d5401588160542007c49d108d001655d8bdb000a2f4c034802f001e2f7467c80ca800b003c0028015005e01a4112834703862f4440f8005001e00bc0348015044a2f74167858d08f20bec62b80a903562aec5ed876500cd00565e8801503862f74017800f000a2aec023806900ae085c10a803a80af032c5ed4047973e0e8200acbd1001e00bc1c9806917ba0014023858d002a16dc55d8bdb0af212440658217042a015c18f842709da02cc29184830246365406f84d11675015e3c488cf173e26ac5a3835b02ba1c7201dc0e100ad00560078bd100d201747568bdd0b1a011c3a7802f173e0e4c7a690131b2233340028bcf1c3603d403b8abb17b640142bc82dd09ee12445c080cb0a6a39a433e84cb002a39fc0e88217042a264c3c6865712da01b46d3819d02ce36647a1879900c60c7c0cd803b09da120c60284d10f222cea031cfc7205a071c7c5806280ef0384383831d06461d944fa4071965e1df2034c00f0b8a01a42e1807a80d32f4400785c517aa1aec6e340638cd603a202bcbb30e0d014e3af80c4809f184431684fa807f230c5e5858a805f003c01785c517b22f4401f83a100a5011e5ea881b11861aec242403b83361a72017cbdd005e0014007803f17a201745ea8b9f17b2275c4ad86bf0ce62d8453887ab007615c46b382150ade159410b89fb103e2cc40238bf3119e1dbc3c58bdb08ba3762023cbcf000a071c55d8d6f17661b7c09781990f2100ee017800f007e2f4402e8b9f17b2275c4ad86bf0ce62d8453887ab17ba163401d881f00c60bec6fa804f17e6011c2858bdb0006015a031cbd913ae2f445b08673007e29c4160841712b6207c03188cf0f9a1e24285881d05660732031c02f007e2f4402e8b9f17b2275c4ad86bf0076013a02bc4910e19013e5ec800f13ae001453889fb16862f3c3398b610f560b045ee858d007e207c0e38abb074a2fb456b8b4b17b6359c49285350cfe03e400185a30612086c3e1402f97b200bc01f404797b22f4433982850a1500ee5e8804f17a22f645b0803f103e003c4eb867317ba083401d8a71173e011c5e78cf10a1622140be8284809f00ec5ea403f97b200fc5ea800f009e014e2e181c6809f003c5e9803f17aa08340f3817317ba1d745ec89d717a2) (ReplayFast.packedGroup 6 0x1c3ce87a500da2f644ee8b6113d216847568e2d0122112c3d38bcd107221b43968f4d01fe223457d8c9b1f3e02bc3c58e1b00263e2413b802105020354328846f04e60a9473f874f157629b41ad8bdb200a19b46a882c105c6018403980771b52057436588590b4d01de79b874700ee041c6b48aa51b923e9c40a848901a212e47d9884307ae0f546e58a5312b2135c29980e880e701b400d80070f3a1e945ec89dd14da002440f835b0cda2d841608bb7061a2aec8028bdb13d216847568e2d0122112c3d38bcd107221b43968f4d01fe22340578bdd15f6326c7cf878b1c36004c7c4827700420a0406a89670ca211bc73f874f00e63cdc3a3807701ca29041248daf1ad22a946e48fa7102a122406887e30e76039a083cdaf0ca6092207ccca11c09039640f846f1292301c3ed8b3f015201041ee85e3149e1fa42f8407381aa093c0eb406d979a0084140827701aa006c00387a70ca239fc3c58e1b0012259c3ce87a50e5a3ab440f874f16623d34716859f0122112c07f8839111a21b457d8ac715762f745ed900501b23e7c326838f08de0d6c5948d81061a09fc79b8cc101ca01cc5b08a611b4e2cd442e81f91b5e35a4552871f0232122406881eb00da039e2ae8d991cd2375a072c2770036001c3c58b3100122f3457d8abb17b6035401082810f4e259c32880d908de0e3c59487a506b60c3413f8f370c9a3e7c8028ac71d5a38b4048844b107221b43968f4d01fe223473f874f1f160a8c3a38119091203440f58dc9154a35a4734896a81b3207c447810c804f009c64c80d8802738b418040078012001c5ec8949103e2cc40108b9f1576275c56a8bdb15a6276c0ab80130c022c0c58580d681b3009c11987590fea18d434340d797b2207c56b8a6d13ae27ec1468673076a21f40c340b997b229b44eb8b9f16c225245988b6714ca00b41ad81df03c20b04283862b10ea01e60878308805b2f6453689d71a6223bc17e810e8027006c5988b9f0042001c5ec800915762f6c0ab8b61103e275c56b8a6d04ee066c4bf802d089a109428f801316860b8c3398830805b09dc010897f033601e45988b9f000e2f640048abb17b6055c40f8ad715c600b421a851f0172293c00d8b31173e00840038bd900122aec5ed81570336207c56b8277005a10d428f897f00f229b44eb8b6112922d9c53280d717b223bc11385f91461035e1ad81df03c23544160862b05c60c245558b4281732f6453689d716c2252440f8277003602e41ad83dd0cca19b44338d5105820fcc1718ab1168502e6185863b06ee314422c83e0805b006c5e68021033609dc004881f173e2f644eb8abb01a62f745b08c9b14c22b5c536846f0502035445a83210a22004c53589fb0ce60d6c62a8bb71b0a359c523802d01f101e6004800717b22e7c40f8ae316ea2d840698bdd1936275c53089db179a09dc4a48b3100420a0406a82a711c2259c55f8195033218041f08b0316161c642cb86470cbe301c4d38a370c762edc03c4007979a2524004881f16620084140827701aa11241c7846f173e2aec5ed80b902ae0c6c0038bcd04ee03540108b31001211245cf8abb01720e3c18d8bdb02ae011c45a819b157e118c1528a6b06b62f6c237838f061a19a44438d8502b21f6c2028ce4800f03043008ad716062c2c5698ad5017a031c06b80210332065456a8ad317b62e7c13b846f071e11244a4881f050203540638043024e29ac53b828d02020d6c5328349011a2a3c54d8d8518e61c645e487db05a6001c2ca8405077a2a4206bc043024e00b4535828d020230646a5835a818f1a046c08d6312c635d205eca4d14a230242cf400980362cc4010828104ee03545e989f5001207bc61c820b0412035c3d08ba102ae03644a48abb158e17d43008ad717ba2b4c56a80bd0b3603945ec8b61179a11bc053871b17920c2c1e5835b13ba19a40ae8bb70ef2141c20a88a31352073c3f882bd018d03963408d5881b3035c3d08b3113ea00845d0815700122f4c104820b04ee035455d80bd01ce2f645b085fd179a275c23780a7197629b45ee8bc906160d6c3368bb71aa219741718c5509ae2d6206bcbd30012082410589f5004209dc4c38bcd01ae02f65e9827701aa00245988bcd03de02f45ec8b6113a227a423780a7143e286438d85ae81af0f8423782c9063500265e98021050209dc06a8009179a1dcc237819503320f842fe8684818f2b1c5ee8ad50861002613b80d5003623f45e9802105022f345d3877305362e840cd8009017b2f4c083400997b22d844e882d90ab6002405e863f05d502f64a48b310d86332a004cbd916c22e844a482df16162c0c0048b3111ba081c2ed84b302c20d6a04fc1eb079e0342031c81f0eb221fc69284ac80b7207c43f832704ee03544478b7b054e2f3410984731c4100865e7805b158e2f3c321801b179e027c063881f00c6275c55d8bdb017a29b45b08951161e09dc3c580d500422aac07240bd84ee02f2063cbcf00c609dc5ec80bd879e190a04fc06317ba09dc04f8010814700a45f2409f97a6018c13b802917ca027a008cbd305f600445e6409f979e2f645b080c680c72b1c5e780a300c602f410a8217013e09dc2248b31074a256c0608887116a2f3204fcbd912b62cc40608b61013d02f65ee8bcf00c609dc0518abb17b6032c293857f0c86)) (q (ReplayFast.packedGroup 6 0x28744748c7309ca021400582730066053c052404584ee001c235802113ea2b1c5ee82fb007601145e68b211ac1011613b800701462f640228ba116c231fc56a8a1914222b4c259894f0f0d011613b8021000e000419389f5130e03541408651032a0f845e6809b01920a5c1838329059a2b5c17a400180022542005cbdd05f60a04272827308c6021415280348003000400584fe806b289c0198be6805f2bb40bc82c280173ab40228c9104ee001c2358021050203544eb8bd908922f94563832f06522aec5ee8bdb05f62a840238035008a3244017827713ae2f64224800713d6006c4f6834f15762f6c55090051c5a00045e9874f1cfe002c06a85cf1e6e17dc563864d1f1629445228f9f103e0234302840703f2369c10f80831cd221c44b5886d1ad218dc0ea82a30232122404f80ad1b32375c42e8e1b161e233c1ad82bf168a0fac1b54035943a23a463984e504e602145138033179a118c1528034808b00045e98515173e00bc0008bd3103e001c010827701aa01145ec8abb14da034c5718bdb17ba2b5c2d08b6b05f601a45d680851662138406089fb00c101a613b800700420004017804517a6207c5ec8b9f15c6034c5ee8bcd16420bec5ba85a115ae2aec5ed846b01aa0f840068b151a82013c6f08003143a0c0c34c8c69184a13ac22782e3144a152c29e862716062c2c1e1404f97b229b45b08bd3021e2c542eb8308808b09dc003802f08d600045e9881f00420a0406a8449071e2f94197832915762b1c5ed8bdd008e0bec5e68d81005a31cc2728a1d11d209cc2318085054a289c019803582062f9c647837d06f20d4c40c402d979a0bec5cf8abb17b6011c1c7846b0502035418682831bc210242d0859511ae2b5c569835b069e00b41cd80f080672f7429e84ef0b4900be0008bd319362f6413b838f000209dc00389e317a62b4c5e683c900660d3c344802e80672f4c56a8ad300ae2e7c40f8b7b08e22c645ad8a77062a0a34532835b009e286c54686190612084c49a8ae0805b02345e684730892040453b85df0c32010c31f893300d100060168bd913ae00cc01a802d000e2f645d08ad715762f6c65d8001008900ce0168bd913ae09dc01a8021190206544c3802d000e0f842358bd916c22aec0148ac717b62f7417d859b006601d420084930bae15dc22982c7181d00d64f1802d17b22d845cf808115aa2b4c01a8c2f0f42327c48883eb140e12cc1ad4035805a2f645b0808100062b1c5ee8abb17b6001c5cf827701aa278c04d8699179a0a6c239802116d629b4140801b19021e9c5d3829703de0bdc249843d15c6166c53f84e7138e2dcc1118b39120e04b4300863f0b562c0c58587f7056207642908336805b001c0518276801b09dc22680d5000e0c5c634400784ee001c1d2827701aa006c01687a1000e2cc45e6846f00e60034193807917a6206c47380351249003613b802d179a001c0108281001a0bfc27f40358b4200d203cc0a70b260a6c5f8400d805a00840cd81950332098c413800d04ee03544ad8b3100e62f342378007061e029c2c98d0913221c6c17e8b51168e26a42bb852c801b006c01687a1166209dc06a895b17562c0458581a117a6239c3768bdb00e62f34237800716a22d2c5698b4715aa0c6c61780cb01721c045ec8a8f1536197c4e0821301522f1c3ed800d147e23d2039c02d04ee2f34003802100f2299c36e807280f32a54016801b0f42256c5988bcd104e01e413b830f022501e65e98b7b01be11c44ce407397561bb45ed8073158e07b45ee407397b2153424d86d106b500d619386c314aa18fc0548a46805b001c13b80d5005a23f410a8021050201dc10b8bcd08de075c3d38553054a15bc2b2856908c601cc5e989670f3a1e944ad881f1662167c06c8abb158e2f6c5a58b4715e60d6c5ee828b01ba00d4010800704ee03542378abb17b60a2c5638bdd054a0a04068852f1c0602a4017403597b229b433689e710422edc07282e301f100b65e6827708de01cc5e9881f003600d418d80070b1a2cc406a8021050201dc4ad8091169624943008b1116a22e7c45c8ad7168e02bc5818b0b005a085410b85650cfa034405c8a8f1536270410980a903ca2f1c1fb8a470a5a03ca016c01b166209dc06a800700420a0403b895b012218040398bd3103e2f345a8803506362e7c45c8bdb015e2c2c5818b4715ae11bc2c68b4b124a383c34f802d151e2a6c4e082130152079405983fc805b2f6453689d7173e2d844a48b3116ce2994016835b061a077c0f08c73058218ac17c807881a319f4237858d089235f43d180f100860404535834906b636142e68bc681670fdc2eb82fd167e0c22057cb31006a01cc5e980d8806b09dc06a800700420a0403b895b01222f340398bd300ba15a42b2856f166218045858b03160e09dc2378bd311c223cc1538b1116962d4440f80d5158e2f745a3867d006a2f4c40f8b31150e041410986891442076c1ad403597e202a41098883006a270432f8597134e250c534863f00821924078883c81232f3413b80d5000e008414080771662066c26d846f11e22e7c4178a8b15762f645ed8b6113ae055c091867316ad01de2b880b280e709dc06a8007004201b60e98bcc8013207c5718a6d13ae30bc5b887010769001e00385150011004e053886b0511001e004881f0036) (ReplayFast.packedGroup 6 0x171c00d8643179e0a045cf8b3115762f6c4a48bdd0b7a16d406a8449071e003c5b0867316aa298456b8ad3002a1e9c1a781c5002e36143ed4015979a2cd456b8bcf05022f6c30081570d02358c26b8101011a0f1c1e283c10c822b6c1c8815d18e60e143658201054e21541f9400f84ee00042e38643179e0a0455d8bdb0b7a16d47c5800f0f4e1e940e28023002a300408181f70a91003e06d864d04ee0e3c00d8e2d1b4e087c05f80010b86171c3218e1b10ba020c5e6846f1f3e002c40f874f179e2e7c5988abb200a2f6c7a68bdd15ae055c0638373038201c473f803f1b5e3ab44648d691cd2003c4b680b1036a375c08c8d99091201f4010402381b609dc1c78449179a11bc55d8bdb17ba18143ed8349029900860f5807a802f2f6c00a8c01020614bc063400b84ee00042e38643179e0a0455d8bdb17ba16f42da80d517a600ec2cd800b00421e9c3d08bcd16b20a6c053846f027e09e41058bc915ae00f400b81c5016a135a010c00b17ba2f4c2cd82770002171c5cf8b3115762f6c3218bcf01aa2b5c0ab8bcd03822d6414d80a708de049434c8017060e056c5d180b504c203da00bcbdd0b360bcc1fc80ed09cd002e13b80010b8600845b08bd30b8e2e7c55d8bdb0c862f742de85b501aa2b4c00587a70f4a0d3c689866d16aa28445db8023179a04945ac400b804209dc00085c312922a1c5b08bd30b8e2e7c5988abb17b6190c5e78bdd01aa2b5c3008157179a2d64053846f024a1c6c50189b112e625bc24b8017001600dc3368a0d141219541ad400b92922cc43008bb70a0e0584005802516a9008613b80010b8e190c55d8bdb17b200843d38449071e2a842da85bd17ba008e5e9859b179e03545e68b59002e0a6c053802302b605a405a80f7045a14bc388402184ee2f642248bd30002171c5cf8b3115762f6c3218bcf17ba2b5c0ab8681071e2a8400bc59b179a0704053846f00a5004e4328012801b1d3c5cf8d69007e3ab2005c82d06b5001e1ce816e8003002c00087a1104e2a4a000c00b0002001c010828104ee239c5e98bcd05fe065402f800d17b2273c0008277000e00840058bcd11ce2f4c14082ff032a25443d088a90dba0a9c45588a3172e017c006801700522b2c5ec8b6111da32ac58188dd16161c5c259811f07d62ddc53687e506760202014c28b179a2c8414082ff032a145c23980c9013603545ee883f0b1e024c2488557060e161429e84d301420bb412282c6801b030c3d9400b958e002c0008bdd0b1a09dc1d2800708d60bec00683f7015200a410c8b27065a27d424880d5004225c46348a8b17ca085c10a820d083225445e68b21090612bc16382e3005900be3a8829308c100b65ec81ef0aca275c55d8b61005a20840018b110a8d00b65ec8bd313ae2d84087804f0bae0252014c27717ba00041d2800713ea124406a8021001625c46348a8b17ca085c1538775159a2f644eb89fa801b2f7400580010052265413b800708d625c45f28bd901aa273c17d83a518d22a2c1068bd3021e0032014c007000209dc06a800b041a2f4c4b88be517b2273c4fa8491074a085c0f78021054e32643ba8acd05c6189c5168a1114261f4443f800c801700044fa8277001600a400380d500420a0413a82a7005a0c6c5ec8bd3074a11ac17d84910b1a0cb45b08b2707ee275c2bb85d7015218ac18480030d321d8c5a587c0805327d400083ee801709dc06a8021050209d47078199000227d4003828f053a0e9406a802918d22b1c005402d84ee0354010800113ea0a0413a82a7005a0fbc5ec89cf17a62d842ad8063001900b613b80d50042000403640178d622f6a005c44305162f740058b8116fe15d407e875103fe0dfa006c27701aa0004010828100ee003455d8b61000e278c00d8057158e25445ee8ad7179a2c8400b8081006609dc06a800100420a0403b8007001a2d8455d8ac717ba2b5c5e680170102000c5368bdb12a2006c4b8832911fa0174272830d01120d6c34c86150c5a00b40b98a7f0abe132c171802f144900ce6458443008a120c20e82e3144a189c5798b03161628ac05b8032808b09dc06a800100420a0403b8007001a2d844f18abb158e2f7456b8bcd002e02040018bdb12a2006c02b828b11fa09d402e82a5052628a4019841d09961044272855f0a7a14bc0448cec806729b41718a250c4e069c5818b0b15da1102016c7f115da1b2200bcb2117b60354140807708921f641cc80fb04e2120c63980cd0116010c0dc89548017110c145820d01aa2f742c7849116fe2b043a880f509d6025c17b816e800301140008bd317050006000804713ea01145e98c9b00361d6440f8277000e11ac010828101aa2e7c4eb895115c6034c56b85a117ba0bec5b5801717ba25445e6802d0015005e0348017032a2eb40ac808504e6259c0198b3109c229fc31580c10152093c02d4069800e2e7c023804517a6207c0698bdd05f62b8c2d08ad713ae09dc0108bcd164227d464d8b6107c237841818a1d05ea19cc16a405b87f20c9c03080ed096e12f41728bc5101a02ec10282e6808f00040228bd30eb2207c13b8007064e008414080d517b2112455d8ac717b62f340238277000e2f6455d8bdb089201145e9800113c6325c02d857f11ed011e005808d18fa2bfa005cbdd05f6011c5f28329065e0e3c235828101aa))) (q (q (ReplayFast.packedGroup 6 0x1ac1b640038022004c0068001173e09dc2e1801117a60074007800313ea001c004846b17ba0bec2de85b501aa13ac593813f002a2ffc324401587ee02a4270817317a6207c5b088ff0e5201045a4891b1476238a009c2770002170c5e9881f001a16845cf8ae2802309dc00480c9001f2b5c0008b9f04ee170c00689f516c200242358bdd05f616f42da80d500222f4c40f801d002609dc00085c3001a2e7c06a800913ea00445e9801d103e2f740078d4100dd003e13b80010b8600345cf80d5001227d40088bd3103e2f7417d8699001d004e6488a61116613ac2ab84ef002500465ee82fb0b360bc4273845301c1001e006800b179e0a0413b800917ba0bec00085c30b7a16d45cf80d508922aec5ed80070086004456b801717a62d0c00e83bb078a337408084dd0286051401a401195ae002c5e780070086006413b80010b861124004846b071e2aec5ed800d16c20a045ee82fb0b7a16d406a801517a6207c0088bdd0b422c5427583c1027e0402008c9d713d1001e13b80010b862e7c2e3800908d60e3c4a88abb17b600345b0800b179e2f7417d801116722f34590800717a62d0c40f801d188e0eec6c0802719ba25545308b1113be2d3a00bcbdd0cf60082008cad704ee00042e18b9f001211ac1c78abb17b62f745e6800d00ce2f4c00e8d810d32207c17d800f89d601ba006c00b179e0a0413b800908d62f7417d80010b7a16d406a8bd908920e3c55d8bdb001e005c5e68b21004e00340218059024e008c12c83d8801b09dc00085b50b7a2f740048abb17b6005c014801b1c5a369c10f80bf0106003c0048bd917ba2f3411e88711cfe09dc008874f0016386c42e8bcf002e2ce47cf80010b862e7c2e3895115762f6c802864d1f16007c03f86811b5e3cdc58888c9001a1c8c300865703aa1e8415181191d5a122403d8e69004a07aa014cbcd0a7a2f641c7844915420354183808f0e060de41ac857b005d009e26c87b6804b375c0624023979e11ac02681c5180207ec0358cdd091a161c3a8401795ae003c13b8bd9071e1124000800908d62aec5ed8aa117ba0e640058bcf05020bec2de85b501aa00545e9881f179a2c840118059024e0614415825904aa0c0c00b8dc10a5e05cc0524023979a2c845ec8bdb071e1124550801517a62f7417d853907320a0423580d50d3216940b9802315fe152404685e518e60c0c15388e7010a09e2011c173179a2f6c17d868102c614bc5c380a51771003e13b8bd9071e112400085c30b8e0024235895115762f6c5508bdd0732002c5e785bd0b6a0354007853d15ae00845e98bcd103e2c840118bcd17a6049c02c81850c9200e4415825904aa02a41818d290aa9008e011858707ca0fd426e860509a6023412c82551b820c0a011cbd317ba2ce45ed869914fe008c2bf8b1c80471f844aa816316220d54181402197ba0e6417d80d50b36021c0b78453048a31cc58d80550681003e56b8277000200245ec844908d60e3c55d8bdb00ce2f4c5bd800b179e2f345908aa117ba0e6414082fb0b7a16d406a8539001e0f941fa8605011a31cc18180170a5e2e1c269803904aa0a4c02c815519fe1cd4047401797b62f3c1818159178a353200acbdd073203542cd803b010e05bc07a8a1d00c9004e5e68beb013a0a4c6fe400f979a09dc004846b17ba0bec00085bd0b6a035445984e109d6155c0b9813f00b203ba005c2770002171c321400787322c8400340098012002c3d2879d0b3d002e13b80010b8e2cc400489490c022b5405e400984ee00042e38b9f0b86006c55d900517b6190c70d8bcf12921cb45ee8e2d00161d3c40f80db1f3e2f346d3808310ba003c024804b008600f400b8b6114c22b5c56980151f1200243d08af3069e3ab44a2830d136e26c46ea80231cfe21c40124009803638b413b8001173e170c2e3800b0e9e207c06d8bcd1b4e190c5e7800f0092012c021801717ba2d845308ad715a600547c48b5516ea2b54041846f1f3e2cc44a480d50c02004c5818b0b1cfe21c4013802100123ab2011c46f007603aa010c72d1c5a369c3218e1b10ba2aec8028bdb10da29b470f802105ad0056321846f16622aec5e7894917ba0e3c3d18d63002a0c9c588834f128a1e5200bc2770002170c2e3801b0c862f3c00780491e6e00f40218e2d1b4e087c05f8e1b10ba020c06d8bcd08de3e7c005881f0e9e2e7c5988abb200a2f6c3968f4d17ba16f42da8bd91f160e3c32680150f421e9475680230bee1024202888d00560a8c038886d0e8e0464244807b03d6372421d8aa50ac235a400380e2802b2f6c56b8157018d003e13b80010b86003c5ec8b610016207c569801b002a0d3c3368bb70b8e190c5e785bd0b6a036c1408b9f15762f6c3d381c503ea1e847568b5516ea2b5c5ee8a611f1238b470d8da710ba020c7cf874f200a1cb45408b09058201840148bcd08de2f7406a803b16b20a6c0538111024a005c3bf40299cfe21c4012866d04ee00042e18b9f16c22d542e3864315762f6c6d4815d0d96305c0bb86d91239009643680219e6e38b46d3821f017e3d341c6884705461d1c4df848900f612e47d381070455005e32e8050802b002c598800f17b209dc00085c3103e2e7c4a485c70c022c2c5818643179e2aec5ed815715a6276c56a80d6801f036c13b8bcd08de00042e1800b103e) (ReplayFast.packedGroup 3 0xc2e1800f17a6002c5a182e3173e0074008800917ba14f40038b6108d616f42da80d5164e2f3402c81270ce60f641498e050f5900460008277086e003c009800d00022e7c13b85c3001e2f4c00e89f5000600242358bdd099e002c5a182e30a7a001c5e7828105f616f42da80cf00ea2c9c53f8307015602645e680111c0a275c313401185260aea007c27713ea002c5e7800917ba00ec00783e116422f32007c277000216d42de8bdd00120bec23580030a7a27d42cd845301aa2f345ac80a709ae104c5c3400395ae09dc000800917ba0bec0058bcf050227d4007804300062f3c235843307460e9c63981c50062)) (q (ReplayFast.packedGroup 1 0x2b545cf8a6b0b3e2a744a386af0a6d00065e88897000a2b1c56b8003001a001c005800f16860b8c000800f002500060008c910a61000613b8001001a) (ReplayFast.packedGroup 0 0x7))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x808080800a000000080006000000000000000008000000010000000000000, 0x808080800a00000008000a000000000000000000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x808080800a000000080006000000000000000008000000010000000000000, 0x808080800a00000008000a000000000000000000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080800a000000080006000000000000000008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808080800a000000080006000000000000000008000000010000000000000 (by simp)
  refine peel_all [52, 87, 157, 158, 175, 205, 207, 219, 227, 235, 243] 0x808080800a000000080006000000000000000008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080800a00000008000a000000000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808080800a00000008000a000000000000000000000000000000000000000 (by simp)
  refine peel_all [157, 159, 175, 205, 207, 219, 227, 235, 243] 0x808080800a00000008000a000000000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
