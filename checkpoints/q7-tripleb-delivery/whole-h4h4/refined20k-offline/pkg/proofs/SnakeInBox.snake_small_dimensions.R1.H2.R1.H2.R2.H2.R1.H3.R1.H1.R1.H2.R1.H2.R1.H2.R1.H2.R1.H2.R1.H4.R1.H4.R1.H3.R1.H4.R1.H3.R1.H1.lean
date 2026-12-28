import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2b4558a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc5588f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2dc59897) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x102139) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c31847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac3182b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21642b819) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ca334628c3)) (.fork (leaf 0x105163) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642b855) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xee1bc33847) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631461883)) (.fork (leaf 0xd619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x108139) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x10e1bd)) (.fork (leaf 0xfa1742a84d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43a859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c45682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b61742d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e851) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f636c6989b)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x103163) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c63857)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11620c05803)) (.fork (leaf 0x15a2ac5288d) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x10d1b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1742681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2944a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x72064)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20238440861)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x105139) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0x128820))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1de39c678c7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc54839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xc21742681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xba16c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b435863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8b1)) (.fork (leaf 0x10aa13) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21842c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f87d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c1081f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822e45b899)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1622b45282d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c237c6789f)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746a89d)) (.fork (leaf 0x10d18f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b616c2981b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c43786d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1a233c668cb)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xb215c2a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba1542681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b2354698c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233464851)) (.fork (leaf 0xf21d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10114b) (leaf 0x6704e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3182b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba15426845)) (.fork (leaf 0x1622b448831) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x202384688a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc48742e1943a287c0c242df923224540c442dd965a1574105819904fd0b6e33d8b2485af150428a42d593c227ac5a042d38a8a2bc459542cd93220b32168c9cd138e2d02167c17312da0b364ca8188859719fc59242c9863a060a152c77f17c21de2151c11d023e061a150cb2b0a860254122429f97321f5214ec5430a290a6e4478a5b14590a4e28a8291877e0ef40c1428f921a2cba0b9cb3112d205cc4b6427d87620eb40c1427b876a0ecc0c14279870a0e2c0c342779fc23fc20e8c1d11c5909d60e88e2a84e70744714427183a2389a137c1d11c4906b60d68d4084cb06b469f4259835a34f2129c1ad1a75090e0d68d38836f06dc6994241836e34c211fc1b71a5d08f60db8d2c847706dc69541b98372345211cc1b91a2508de0dc8d10846706e4687423183723432117c00b1a09089e0e18cac8447070c6554221838632a210fc1c3194d08760da8c8a837706ec63d4219837631e20dec1bd18d907260de8c6a836331740e481b1189d085e0e48c4a841f2c8c455415b963a056a0f4c8931665079e4538a4883cb2c9c04b84610225078e3bf8bc90ef9078637a877c83bf2cbc26b830306ed07763c186e10eb5076e35a86b716810766599888d14b628ba0ebc88d14b6230208bc117164d075671f8e4103a722a41828b2e83a338840008e22839f2cac15f86ff0fdd00a6593811300520462017c34f005e0d5a0e2cb290eb62f043ac41bf99063214040c61301022cc204dc62701362caa0dccd09032e342a0dbcd270e0234a20d9cd431a8a06be3908b28835b34d40cf8d3681a7194c0698b2c835333d46798cc716f2332207fccdd01fe337a005c00b19de337466f81ab001607040e18cef035232746568cbf0016070c0da8cef035233c466a8cd7198e332465d8cab039e326a0d5ccb116ea32ca0d4ccdf19ba324c5b48c94801707440d681c3195e070465081bf192206ec64081b9035606bc0d981b70352002c7f78fed1821002e0058c1e835306a461641b7836e30da0d9c1b3188906be0d78c54835706ac63241b9837231ca0d6c1c3038206d40dd81bd198633146588cb3195a327464f8c93192a323463d8c6d038a06c40d68c4d189e312461e80df1875071662e8c5718b2041c0e241d1838607040da8cd919b6331c66481cd197e32b464f81cf9916320c5b08c84839b33246638cb116e232ca0e4c1c91872062c61d41c9835a30f20e2c68b164d070e651819d194907060da81bf191d06d60e081c3036a06c40d68c5f18c231646268c4f189230f406d8c3a838706f463741c1837631f20dfc1bf037a06e463841bf837631fa0decc67000631a20ddcc75031a31da0dcc1ab036a318a0d5c1af0356314a0d7c1b3035e310a0d9c1b7036630d20dbc1b703723fb47f58c0e8373002c60e41b7835230aa0dac1ab036231420d5c1af035631020d7c1b3035e30ca0d9c1b3036a3fac7f48c0c836b002c60d41b3835230a20d8c1ab035a30fa0d5c1af035630c20d7c1af03623fa47f38c0a8363002c60c41af8352309a0d6c1ab185e06b40d78fe51fc6301a0d7c00b182906b60d48c22835706ac0d68fe71fca30220d6c00b182d06ae61281a996423082005cb1d182500260048bbf0015069e0048bbd001506960048bbb0015068e0048bb9001506860048bb30015001e0048b9d001500160028b51000d067e0028b4f000d06760028b4d000d000e0028b4b000d00060008b490005065e0008b47000506360008b450005062e0008b43000506265918b1f1679061e5908b1d1675061658f8b231671060e58e8b21166d06060058b19001105fe58b800a82fb2c54005417b95e6002a0bcc8bf000d05de45e800682eb22e40034173916e001a0b8c8b5000d05be459800682db22c40034159915e001a0abc8770005055643a800282a721cc001414f90d2002a0a5c715000d05263898006828f1c2400341458e0a001a0a1c63b000d050631c8006827f18dc003413d8c6a001a09dc633000d04e63188006826f18bc00341318c5a001a097c62b000d04a63148006823717dc001410d8be2000a084c5ef000504162f58006820717a400341018bce001a079c5e3000d039e2f0800681cb177c00340e38bba001a070c5db000d037e2cf800281b7167400140d9800e166c00240c7800e166400240b3800e165c00240b1800e165400240af800e164c00240ad800e164400240ab8006163c00040a98006163400040a78006162c00040a58006162400040a38006161c00040a180061614000409f8012160c005409d80121604005408d801215fc0054089801215f40054087801215ec00540858aea0022041c573001101e627c800880df11b4004406d861a0012034c30b0009019e184800480cb0c1c002406385be0002030c2dd0001017e16d800080bb0b54004405b85a6002202cc1790009015e0ba800480ab05c40024053828a0002028c0b30009013e0588004808b02bc002403f815a001201dc0ab000900e60538004806b028c002403380d20002017c05f000900ae02d80048053015c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8866588661196506ae2bf822119be33740d5822119ba16442bf858f037a333c65a821f0a9606fc10c81c90ad6085c6238b55189116461108cdd0afe2c946648ccd0b1e06f20d5ccc7199a06ac0de458f996202fc659458d83d6110e159828a864f3b942218ee6819f0c9419381828197033c06581828b1735dc3c58d788ab300242ac8578823304645934589831623242e685a08b0f1e0c0f04585854a0e843c381888b07268c4d58b408ad715ac62d42218442339a2a7c54f1f7116062a78fb68aff088467441bf837e321a2a5c54b192d0b065958097058209121d8c0d503ee0ec2269c4e109a62cfa2becf9515523e5a2bdce93071a3a521d8c18d076215122bbcdc91006372a2bacee5132e3b9a2b9c9ed164d15c6014818689bf00140c344299c0e088c70244119bae37646e48dcb1b7a2e6c6da440d9d26246c74a438f934a2d021bec7ed165503be59280f116da03ba194c4df155e2cba16bc35716a60d4a15fc993131e2d0215bc2d7166903de59280f716a603d2117c7250e560612111c85b165a0adc15f8b2b10c62c9a105c20d0416060a10ec6250d2d07361c78b3483871bfc3ba41c18852265c59841b98b9e17440dbc37d165d06d60c585a0835b1cdc397818481ff0ca459440fb927e24ec0c240dd8822103459f400b8ae215cc0d681b7037634940dc8223043a002c0da81c1038634146798d071962073407d8cb3196233d46798c83190a03743338b2481f7322c64f80ff196632c467a8cf31926325407d8683164d03fe6568c9b1956330466a80ff19d5087610e8cbb045e06a46684223845e06a41118cd519da002c68345738366353a2b8cd611aa108e60d98d4c837708e42b8822119da06ec1118cd68ae3340c1108ce719ba337c6808cf516f633ca110c1bb19a633440e681bd836232da0ddc1b1043a32f20d8c2210ae215cc0dd81bd0ad606c22b9c1bf191115c62a58c988ad715ac5938c590ba2315a2b5cc57009a31622b4ce13000e38522b3ce4d000a393a2b0ce5b11ca39722aac555164e3c842338f1e8aab3c7c1c98f208aa72ca45998f8b153e3e322a7cb331f6a132c7d9454d9fa2069c7e942279fb200247ed4223843a3304113854b0382327210ec2230a9a06fc10e454d8a96326a0dfcc83037e2c9403f8c84848b0914595454b9926026464a454799e633d436486c30311151603a806a8a5f16a433b452d85f60c941734527911e25c2291c5af0eb9146e37a877a8a172ccc0b881591451141e4938b408a072cbc48389110b8a14040c4891f1681140648e8923031113fe54c8a8e89fb19042d485a089f72c9c26484a18c7e19040c24307965e2aac18384a1114613ea250c4a1120d13ee183818489f31de41d08105031113de5998a2f17e228c227acb27026e050434c44f392ce2cc21d0c775028a1de21cbc3a1072e061a278cb2b0916023c0c344ef9dca3b9c1f289ad1661093e1278b2a89db132c59944eb8a362cd2274cb2f04f2061c020832e89cf2834507818489ab1d5c59444cd808e0dda265cacb0a5a2cd2264cb270d3604bc262c6a7031112ee26084c3167d129633e8b2489470a8c0c3803701f107be0f7806a8943235c46e8184893703040618182893311fc23e8182892f2cbc1be838116b20e4c5934495925e24c40c44493966225b45f8896e825f2c9c34d812f0d2d12464b48b30891f28ac599448d84aa0932245c2450496015c244c257030d121e36286c71681121652e8a5914ae296c0c486bf0d822d02241cf6f14be3dc2240c9a9135e0622237cbd71389013602685d3165d0d962a1836488db181c33b4331929a0cc2235c8cb0309118e7dd85491f7911263be8bc50ef5110e4cf899b031110fe50c8a1703090dee1bd8b2e886f35f46c944339b92096c6e544318e320c1a217c97116610cde4538aad066d10b659487830e321b5c3ac43338bfe0cca140c281165910ae5268bf314a1109e36e86d4884b2ca43b4876f0ead0f5649683d4882f04a409c869c88273e7c0d18fa0869720dc424834b165a103e5ca828088172cb4158835a880323144e243e59dca105477343d58d5628021acc83706b1026e1d3851a8133026404d8b2687a33adc76643c39e5a068479743999f7e0e621ddc4730a290ede5d6851c875b1fdc595439d965e13741bd41a5834a3f221ccc1a51f8d0e5652c8a5716810e4e4fc8463165d0c2e38c86fb06150e4642e885910ce0d6c595438f8a3e2e4c28a437586ea1a721bfcb290eca1db43ab4283965a0a0c5c8827e86eb2f1434f435f86be2caa1b9c6e303110dc6295836f83e2146a1b6c7ad0da90dae295851a86bb2bb41ae43698f0a1df21b3c7850f122d021b2c1f10a410d8e4ce8b40834b3f0c0d28fc486c31bfc524435f95ca0d7637f87ec86b72cb4102827e86b32cb442481f905010d363ba8be50eed0d2e596884906010d060a08188867b2ca43aa8be50ea50cde597890917ee241a19ac28316590b3e1678b3084ff09fc5964333929a1efc32585fc8663252c0c2432f965e0cb45d1837a865b0dfc597432b834a153a194c6e916650a261448b2c861f146459a430d86320c4c0c142c986460b22185c1970f621b6c36a4309965a0a540fc8284860f1bec3ba4305832e1b6c39286d4860307ac14442f985122e5c14142f78826103c0c342e59076210c5a042e39216)) (q (ReplayFast.packedGroup 6 0x18b66d18db88b6f368c6df42438486364a2b6cd571add06ce0d98d688ad7355c6b445558aaa15ac3208f428aab15547a8456b8ad609c431e8f168ad715a431d8f008ad3159c31c8eec8acf09bc31b8ed684df09bc31a8ec284df08f43198eb0847b08642b48e9a843307542b38e8483ab075410c823d04de38da0eac1d51cdd08662a982190c6237f22a9c54f0c5e379a2a7c54d0c5a37422a6c54b0b6e36ea2a5c54b0ad636922a5c2430aa63652121c23b048635fa11dc1b3047635aa0d9c23103663562016c00f001a062c023830d00590f564ec81a107a901ae0c680c100e6080c035436d8e5a28240cb86fb0dbe0db2199c18d0c2e0cca163cb13115908e62b682c6836306c411c41c98362338c0e4854d19f508c60d882310a963392209c4130a9d194e20986528d2b3dac7be46939eda3dea348cf6b1ef51a3e7a48f5c8d1b3d247ad468b9e1609d2344cee11df11a0e7718ef68cff3b8477b467d9d6e3b3a33dce8f1d4919e67488ea48cef3a44753467584b239e20e8cdf103a119ce6f981d08cdb371c6ed46679b8a376a132cdc71bb909066cd8dae8017002c6c5423999c608c20d8c239036232e211cccb5199d089e7e58226842f3f2c7e741ab835635ca005c1ab001635d20ddc2171ab506ae333823904ca09040d581bb1a45199e10b8d5e8cab085c6ae42279f9a089a0d2cfc10349153e7d8854e8ca73ebc2a745819f5a1602326cfab0b01104e7c484128a5f3e1429745079f02141a2aac6411e7d09d678e827484e73c6c13943c39e320f0c2aa8f2687870f0c79a46418c7a190478985551e4519061e18f308c7b3bf431dcee90c733b4c31bcebf0c6b3ab4319ce970ad33a042b3c1d51cd5096671e825884a738ec129423f9c7208fa2b0ce350479075613785610ace38cc0ea8e428acf159c72845618ac2397a0e8ce0303a108ce7008232843f37fc10f44299bf60862137c63104de15a46fc84291c1115a62b48e168c63378c317cdcd0c5b36dc2dbcda10ad736442a9cd7b0487359c11dc1b31aa908c667c81c8836715340d982430476346c67b8230836706cc6a3454d99c2152e65a8cca837f31240df4277988e06fa113c277044e15347eb4227844e3f7a13bc2770a9615347ea454b844e3f72209c4131f3a154c7c9441388263e9a297c52f1f36154c7c8452f88263e92283c5071f32154c7c7450788263e8a13ac2750aaa3caa13ac3c31e7109ce13985551e5109ce1e18f3684e309c42aa8f2484e30f0c799425984b209c40ea8e4a84e3159c72c42598ac2399a129c25304b2075472442598ace395a129c5611cc908fe11f825303aa391a129c5671ca908fe2b08e62847b08f411f81d51c8908fe2b38e52847b158473041d183a208f42148e10847b15a470f423384ea08cc2148e0e846715a470e421f84e6087c2148e0c843f15a470d421984e208642148e0a843315a470c4217842e09640d58d1f047d085e0d98d4a83930724129823d046634720e4c1b31a9106fe10f854b037e08640e482170ad500f62db803d1649119e7888f0f08ce3c3c2288f1088cf274459843938726119c59345038ff62cbc3ff88010ffa140c44e81890b8a242c280850685330a5414c852f1651122e2458b2a85272cd429f829283df2cd42a182928123063404881ee871f3b9477384ef071d18ae00088d5114621f2301cb310c1a268c4b645fd831a180c2fe451b8f06146a314c18d00e201aa296c0010a59148e59487870a45189e0c680b7012201aa27ec18b09f9109e0cb84268c2b063404a806a891b06340f744879656058c246448594ae296424384848c2706844d18a008a8b063403983a900d511b6592864908d90cde19b8b2e83bb077459441cf8566073a162c22305890f0659a83c105390c0659682950601075e00281d6881303240c68093075207dc2a2440388122d9c201451f964a19e45e682ca850b2cb41408b870509146659a851f172e146220bc417164d0c2e50f830a816b067405a451d8a3a2cd228ac5151669180628f8b348bff1fd459545fb8fe22caa2fcc7f3165517de3f78b2a8beb1d7459443d787ae2cc22f9c00110f9068e0d18aba8be328b459945ef800a23022b7c907165d069e0d3856e81eb03d459245ed8cee2c922f5c675164917a633c8b248bcf067431e45e592d62cc2173c00105cd178e4b68b308bc3000c2f645df83422802171c2e3165d17764888b2e8bb7242c597414d832e05321ecc3d916610f6e1ed8b3087bf0f7c5984471834211c21eec3dd166117660cf87168baf063403540f181e22c922eac18b00590c46002831085b3065c36a424984922caa125c24b1655091e1238b2a800f001c16c424d849a2caa1bcc379165d174e5178b328b8328c459945bb8eb22ca22dcc753165116c63ad8b288b571d5459445a194662cca1c0c381165d167e1bb8b2e8b3b28a45994115822a2c9a089c113164d145e28b8b348b370a145964287850e2cb217cc2f91659166634e8b268b2f06342fe45958d422c9a2c9c697164d164634f8b268b1f1a64593457f905e2cb22bcc69b164d0026004857889972ca438f8a9b0eb108de37c8b2a837b2ccc54e84cb091d06ae11b81ab19fa33fc67a8cf3035215fc0d58cfd035233cc67a8cff0d5a2c9c66f8ce3199a06f465880d3196515fe5928125164e33746718ccd037a) (q (ReplayFast.packedGroup 6 0x2026001841d030d201e45285f2866f27a419b4805965609345b282489003012c59347fb87b60f7c03a82eb030502fe05f8661164d1fe673e8b2f1d3a3a7c2068e690c690c8642983208fef2cd4102829c898b1a9426247f5964e15e45e7859080b3089402c82288247173c2bc41218242048c59f416182a205840a642ff874a0bfc36247f396522ccc3738a9f0b551fc659486e7153216aa360cb350fe211fc36084988fe32cd4295851d0c0207f413d46c184f61b023f7c1a9046205c466e47b1966622140de479d8a560f5a345c19f03111556598879d0bc9119e23387b104ee06fc3a485551ec115f6233868a84e31ec423382708a0f15f428343c388ce0f0a32ac2770ca910a63a4842883ab09dc3a481bf03aa3a2211fc749047d153e13b81bf0a9e37aa129c74904a519d63a48674837709dc0dd41ab84ee06aa10cc2770e9206fc10c4637837e09dc3a486368c5f09dc0df862e8a9b09dc0df854c8acf06fc3a482770acd08f60df82770e9208f475741b3837e09dc0d9455384ee06fc2a947ed837e09dc2a78de4848709dc0df8242847709dc0df823a846309dc0df8230835309dc0df81a88a9709dc0df854b1b7d0906005824084df09dc3a481bf04dd104e2be84128ca715f4329452f8afa14ba347c7b10d1d1a363d8868c84e7119c139427588ce3c3413a47eb8f623d123f4c7b11e8d0c060b5814c83272cb41598300831f063c0c981828fcf06640cd81828fcb10cc6eb47df964e02c42e184c88a472ca429185af0f0e1f7a3f0c81b102e062208cc1890d9a22745274117964e118408c81170126011c0c1406d80da061a2facb290bea1f7e5ed84d481e300c407847dd965e173c556856e883f37241368dca8833106420f8b3e86ab0e2c01b83548fb72cb414a828486df2cd42a1836e8fb32cac57286ff0bfd1ab667a86ad19e51f5e3668a0508551f4e07f86e704591f4650286cd0b811f3e4438a348f9b2cb40ca82b1050d1f2e44781888f932cb415980bb0b351f1e0df82770476162c21b435186a21f161c38389167d1f0e03e807f09211f062de85a503691efe2fb8beb06f91ece06282950abe0a1224bc1d3092d1eae443848e801709dc6a887ab00151ec679d8a1b1e7909de68b80ff1a3106fe59481bf007a09da3d5c1bb03551e9632c861f0b2d197626b84be892b19742e486b485bf0b7c24a832e82e333d40928cf2821b05c452840df821a037c0c247a38cb219740c2474196521e1c38f8740860b061421f86fd06091e865948185045e1b6c079479f81be036c2c946ab8b3203842c946a98d521aac5a0479d979a10ba3cdcb27031217142644799964e1a9430c859889b3136425f4795914e29523c8cb2d032a0ae4141477796522a74373833c8ee32cbc55585cf0add1dbe17e82e688a311444ef8b308edb1e0c37a877682e305c452441358d621abc5a04129825204d23b4c2b9164d1d9e3c186f303c51d0e59682b10e85163e3c1818886431e143bc431b86420c6c1004129827204a42c741c99ec63dd20d8cdc91016372a0d4c1b10352072207ace711d0d00ae07a802b01e11d9677284231dcd052637a8a5102921df23b1cf531ec51d8640681888ebb227c0c4473f8e7e16ea3a8c1c30dfe1d423adcd9f1b4d1d6615c83348daf08bc36b47579b9220346e544819dca12047734755828604ec2f14203885e04f424842018402080c0c141f783ea07dc0c146d78dae0b623a9c6ff154e070c3a8c0e30ef913d62e78b26826b13d42f1413399ea33cc0998135030d1d3e16c81848e9b0624166889b13191d2e76e8ef2820b0414072877e8e9338bc0f48e308e8f2cb415c8743832a09fa1adc2b306b503ce2d580f30b611d06265873f97b2135239ecaa7038507060e081868e771ffc0c4473785762cfa39ac2b3164d1cc638c871d03091cb66d38dbc8b4f2c9c4f98b270c4a173c2c9414b8b4e06d20a3c14b028e17fa394cb270d4a186c2cc4727966a07e4392c52b0a2d1c8e5928611108217b2390c71f16511b4659586ff0c4a2bb41be42ef8da22caa0f4c1e905de2cc238bc9c913aa0e5238ac8890c551c4e1248b8104951c46447859c8e1f2cd42a181cc8e1b2cd42a183708e172b1c59a84ed03e213aa384c6190d4a1a8a365caad0385058e595825502c61b2a383c7310e5a0612382cb25090a1b342d7851e8e07026404b85928de3116c05e843c8ddb0ac414544f98ade176c0b684f88dd71c9c39181848dd3186440385f68d6b16b40da416982d2053212bcb2b04ae023c12440cb81961ad209fc131027e1662372c723084d1a6e59888910d351b66592860d0d4a0b6a0bac5c102ea123a36aca0714120612369c8850be51b4630c87ff0d9f0eb45f185f88d8f281c36346cd94b629740c4408181022c92365cb2b049a2dac12746c7910e18aa362c2eb05cd1b0659a852b03fe13aa1b8c37116691afe42b8b2a840f0824103818288f711ec23c81828d6f034435ac45b0879123604a807109191a865088a1303091a7e4e8845116611a767798ef507ca3b6475d8ec48d372cc44e584908a0f3dcc28346999e9e3d9234bcf4f1ec109c67a08f1504e119067758efe84df09bc76d463d9d823b6a31dcec11da918e674c8eae8c6f075474146359cda3a0a2b0ce6d1d1110a621485608c67373c6f246319b9e37aa317c54b1b71) (ReplayFast.packedGroup 6 0x87a214c7e9085108ce3f482328ce71fa433941d18fd2074210cc7e9043118de3f48636847b1fa411e468b8d16061a179c2f305cd244659682b104fd243e59789ef09f1243659681f9052a19b2485cb2d0aba240a484cb2b10ba1bfc30c87be87570eac4a08b30920f11041d1843c8dbf283c36f462983fe0efc04986288eb715d476844119bae10442bb875a920b150c37e8b2a8eff171c3bf44c7898e13da481cb2d0f9a2dbc3a1466b9d2624ac74a46698866374a2d3c66b0cd217d2207c5a710ba2c9a0d3c529034d08de111840f046e078a47cc8db0b9a15ba474ca4917fe292a46fc9cb08011de62e387870ef119963328b3091af163c37381c480af2cac159824b00ae0912469c4d7093d233605d8b26919318842c946658cca0b3a463c5c91131226e59889911135230e366889f14a51a8615982448917028c05387190dba1be4350408b8116122a200c9e908010936380824c91831c7c5944805965609540b28804836f2cbc1c08b59036d07267a981c8917f1b843fe87830bb1225e59784e30096167a163c2c7112d04761118855061101de5928295164a047403b47d195322ca236ccb250fa22f0436c48bd812e116c1ff47e99bee0aa46fa41ab8fd206ac3a78d6c835706ac6c2474f9aee35e45c68d648e233aac75483ab12822cc2350c6a10e9d1ae659986e7112216762ce8bff091d1ace5998adb0ffe1ff43668711031111de35986b903110c060f6847706011afe111828b050607ac35f465b8c4a1aaa0a5c8d10295195e59a827b0e4902d632b865b030900ee3038596806b061c244807b0076011401a80b4881f088c15984f50ef10cd6596840f066922ee59889d10bc50d6e1ad8b2c880f0e9c06e8406917306b43ba48b78b9e2262376c1eb0dd922d61e188b39dde3bc42ba8ed10c7522c6596829509360a02071cb290b5e038a1b1c99906c522be553858f0e3e1e022e8caa7069916c659487830dc616c2026c5d1009a2c9a456c6ff154e2922455c07d044922a61d5893d1661226e447855481c7038c2fa44fd814a13f23e8c7d11649226642e81c28fa3183435284a48f972ccc56386cd0fa2020437187ca912b2cb4068879089fb08bc27e48759b9209a46e543dd96620f745b183de8a6314c40d3466d965a0a045b9828684cb19b41328dc91b9637046da8b9b1b6521ce2ae84990a2904e62f481390bd9212614a81f905151ba610287c88d1f2ab42184591820603942c8435189760d4213aca3d16560e543668a3f0dd108fe13a868e843f087c11f47e98356361a347c7e90d1d09663f48f5884a7094c3a482591cf51e5e1298e768f27094c73a466181aa21ca1c7c3e5166212043cb8793071d191e05f8647164d0cbe05f8661164d0aa659482a910922c92194c32f06510dde2158b2f14a2293455881d306ed216e27388748fa31f4459947df8152216a24ac71d09291dbe05787de8e2b281c38a429b85362cca182c0ab060911d623c876e85ff0c7423a82fe902f172440b489392420e5c495868a8b1316b42c4482990522cb20b4c47702d11b1e49d86c6911707a458f88948adb19542b6488984460acc3dfc7bf1655220e47188e1030901e603c8b3e91032cd424c851690ff2cd42ae851690fb126417342739e0e09ca43dc5cf0ee90e8655383a090f301242ea4877852e0a3459f4875830a06b437c87a70dbd21ce06b818290e316d401e834e90df2ca42d487f08dbf1b7c16c486d94b6227c526486b821a062242dc0a5126a229442d4869966a157c275477f8f0e1dea070c10101c21dfa422c89f0ea60622346c305030915f64228b3288bb117421e4305814e028c3d3830481a703240668182817f02fc0698b24873f15f4346439b9cd239c207bc39b073e2cfa01ac035007208a203bcb2500ee03da433c8d511b6049a3f5ceef07871fac78183c28e270e5427b404f8e262caa022c04500a208a201dc03b009e08a2245c02100322cac159848a90c72c9416d8bc10949163e3c3858e824f1edc3da8184803f008400f8cf519e604cc0938b250d5a2c9a1cfce93073e3a5242dc4e7110e17ca1cdce9507363a4a426ce9317523a52320c64104e1212e4a083a7166111ae468846a8d872cd428b8baf0a39176e59789ef0b9e176a2b1c563161e2cb22fdcb2713de164a092c1250d862c922fcc5f917be17ea0f3caa503cd181632586050f5220ba422c6e71532123a2d5cb290b6a21242d5403f844a00fc1154843965636cc2bb883d9b7a374a3f7cb2519921fba41dc9ef164d122612a848882431f1409048398a56148241ac7830de61df21aec35d165520c64a18947030920be4a386230b2d1dbe1d982eb06261dba40ec19b001a0c8c018881c882337642088db31b7920a61438b6f04fd208e3668a5090432cbc0db8ba106f50dd61ba8b26903f03342ea481d8306126c2ea481b8b9a206638e85a9036906c60d887570311162638e8588902f1c7427e47e18192115a238cdc90fc2372a22bc0930bad112e3f48f568243130425d81210896115c238435786ae0d4c01e869f0bd920565cf83da8ccb18340c446638cca198c0c2411582262db408a4169832205a2409c607110e06121cec04b073917c62f88b329023294c5f08a4c901f025c202408196662b1c50285f080ff01fc040432986f60cb419481d3149117c62f88bdb0b41)))) (q (q (ReplayFast.packedGroup 6 0x1edc01d40e996522974371891d028a0712071c0e3166a07e45858b2c81c703a459a8b29096212dc2598aa701c60aa441b883f108e19b407580f3128224fc49d85151666280c4cf40f3896e20dc25982a9050e088c553883f108e03ac38f8835166a273c25886c309da14ac5998a990dfe1d44501894f0efa06243a28b010c061c4a075c4b3096e19b45938287010a088c5968b350962134426e82ad165e1b0c4f784ed0a5214945998799167e2a6450181a1129e2c043cd83950da1038e5998b0b01d22cd459484b1094e12d425b84b3154e2a64071871f069616c436184ed01e6250449f893b0a2a280c577853f133e243457e8b010dfe253c0758a5081e72cd425984b10d8614ac2768b0b16521c7c54c834b094e12d425b8a99139e280c57e8b01069d03ae0c484850c1a09b2071cb29153209dc5858b2d01d2273c59a84b1094e12d425b84b3154e136426e8b2f14061b1c36184ed0a56253c5458afd1602038c1a789410a2a2bbc4c287bb0c1a03ac24284c509ee2c9c36e866d053203ea071cb2901c616bc07981b50bea1b7408081850c0e1a021a7c94f06ae1834366834e86af253c07585e3090a05041a7c37309ed09de5998a8d14ee2364597834b096e12cc25884b5094e233c5418b0b165216c436184ed165a273c59a85290a4a253c0c4860d01d61314593866d121a0a3413b835681d72cb4340826d10e20a54075828081d303a4599434b96521e1c2d784d481d32ca45958b0b166a2cb410284b309620f04544871f1532273c25384b5096e0d3c154834b178220fc4238993050e19b404282ab164e205c38786c306e20ee427685290a4a27145808a8113ca253c1ca83a10b4213dc44886dd00de204c074895f09490d3e5948b2b16162cd45968205096612c438f8a99094e12d425b86c306e213b454085b10a462cd459682050782273c4a7834f0312183434d434f965a2ca429185b1031218341a78493066a050414a826c869f1834387834f01d60f2445d814104d90d3e1a7887101d204e24d0c6510c8a0d6c593498f97c6263a4cfc53f15de2c9c37f81ad10ba04340a48751031226dc3cc499d910e16824cdc8d90e5f27bc4e242db931e2622073c0e705b51b7e39786f90dbd266610585148077188c01d4997859a1834249417982f216824c9cb2d03d61f324c7c0b1018e1eea4c4c7990f35261e058879a90133b947738765101212024c2c0af01661eea4a7cb33111e253a2f9c887114617ca4c0c89b0cc925fe443849092fb031c05984c50b2a2f1c3cc42699b9209a46e54921898a1dbc2e187ed97a216523f4c5bf03091eee3668a530856227437b81888e4b0ee40e641e795da079a343c6f70855114659a83af0e49109e37e842684db147c04a826d08a20b6a342c6370c710e8634284c50d0e0e823a4c17902de293a388c9210311193649989e9138915a6148852c86a719341cc407997f209c2037c34f06a601bc03c4271939e24cc138427789b61f12138c645037f27b44e240bf8e2202fc3dd87e904e21d240df82770ad23bfa3e3c7bb017e1f1a233c711017e1eec3f484668c731c4431c41d58f7602fc3f481d48a9f02fc3dd854e8cfb1c4433e43d18e220f4231bc0bf0f7618da317c0bf0f7618ba2a6c0bf0f7615322b3c7110f7602fc3f48566836702fc0d94553817e1eec2a9454b817e1eec3f64243817e1eec121423b817e08ea0d4c0bf035110de3dd8436873b1eec05f854a84831eec120400b8f76002c6cd8db084df1c443dd80bf0fd209ba0d2c39d03490e661ce839892ef1c4475949758f7636624b9c7bb1b2d25c63888eb49173172445c496f8dea297448e473b8ffa1cea228c451069d1dc657688ac847b27cc3b842198f761c4405f82190c72118c11e496d886636ca4b5cb35039a07f414849699baa367c31649678b9e04bc27c46318c62087a4b1c7010ee9258607f816892bb2a644924123964e27bc091445f88be00224adc5b303112346097890e9007224446844639cfa213473f439d873a3eec5778fbc873b118c59542cb873a2cba136c2db17860b2a12fc80304be2caa134c26d04d2061a4a9cb2b0fcb14fc57788ac8f7736340f98d8e83f72cac6da8dc10fc907ce0fd8b2d0f7607cc59549519eea3b6448bcf631dde245a46dc44b1ecd235646a88db0309253e5998a5b0b41253659682b301a6166a49bc71f124924c63198428812b00f4594406b812a0ea403546158306126c1488614925f0c5c3e28b3f099e0e0240dc64f11b6206a496cb3314b617c20bbc16d02ee2042495c2f7074e0f8212ecdc904ba372a494c16f02f220423f7ccf519e61af435d8b40849f2cbc230804b049d1ebe0c288310be5093e59784dd062e167a118c489049d088605f82310fdd02fe6588cb3044202fc59346699b5236f4334409b8a86026a350c0970d411eb63c98e8a86e3150c1d3852b061e2edc1b845e58f5a1ebc0c2426384f2098c3e244f3966213cc5fd85e4846308c40d486ad19bd234659889cb085d12564688494924f18944c649078cc2116448346ed832a1bb2492cbf9151d204e59885551026124a491cb29007a17d2412c223104a0a0a48eca4f17ea2942368c6e309ed1a2e595885d0da1107620e89a90d150e5e74983971d29246e10f8dd31bd1224e74988931d29245e1e18f5292271bfc52a421f8fd2) (q (ReplayFast.packedGroup 6 0xe2c4104849832a0ae44244a478ac62c1c59a4a459ba608ca51fca5317c6293a4b8c79312e128f6501896a9463088451846cf8d9e2caa516ced91ce628b251ccea10cf928ce498857704c518be131862f146528d62068e68946715dc4984a318ada258a3ecc89111d90d7e502835e828f2cac37f875106fa051c2ff435f96562b9437f835f0fb21d440a3c131028d0d5e18f8356945f02b424049a7965e39fc2bd89a68bf7088c141414794a204340a3818883ef07dc45844f589ea17ea41dc0bb107520d67388834945b3a1c3a24a2b8362000c1344a29939e1b943264a27939e1cba512c32f0176103a407c3b9101d288e30f8592943f2cbc45389f30fb9275e31889d7043d28662e7812e942f074c45388bc901f116c4074921815e2482468c3a70e4d11765978b2710b227bc46840bd817a117248bc7971d15189e104862688af11fc24c829108ad13c624c84f085a72b8c1698916942b050c09b85f7075a1524509c1f309d50d9629583a706c9203e2a1880e90770cbc41d472f8c8a1cba508c4ed158e1b0a41dc83b13891c1e0fc836a83871c1c0c285cd10aa070a505c887100d26c60e6870f0a922cac37f88e8931f13b45638516844f1bfc08641a5834a089a2dbc6ff0b6d25ae4c789b086d70e9c1b5478f8a7e25ac149447799ea11dc679478d8f1a1e3c5a04a01976a145a4d0c31508b925d60d4856a92e7186c35149719d1624be75088f8903b0ee440e4917875e0daa45accdf00f23322299c52b00fa08a20b7c53302dd207629f85148f7b18f445a45b795da229c47444219b3e369c2db84208ccb3b7c77942639b3e1534498896d0a95098613182610f89192605980ad0cc903ae32480ea8ceb245c7ba45818b022c9a245c0ab0f7a122a129c011001e20720e8c1d104a519ce3398674842f074433a41a5834a085a33ec9710cf9241e4b88eca91f325c476441ab835625d2119cdef046521ce6c189728a932bbc2a48b2a900324bc5974121898604823d3c315120d185610086148dd321cc59a458d8b1a2cd201dc93900750e861d08b248be7281c2f945698ad22ca20bcc17916691b9619789a086e30dc459a409b81362cd236fc9e9165e0e4c4f6880106f51a8647c8b2e8c531ba459644fd814213f2160c93f058112ce3d386de817302e425940b7816e18a2334c7b514121bf4372415b81fe056a107c1d3041d18ce33486a0885318cc21449ff878618f477749fd96561edc311885506b926ee2e18578826733d467989bb026527ee24285df07290bc617882e6812301d4048454b8a9610a2388c7110bdd276e6e986308cd3276c33445ef859a1b342f7818893f3150c3854921964e02c4490454f800a122210fc54f043d27de4f689dc93eb2c9c3128aed0f32166435586cd123a294c37b889f0989279e325864f0309278e30e898c8fdb2c9c26287ed0991274621b85b691c3274422784928c6718bc2198632847b2cbc46c823c8fbf23843ef49df95da229450b88ac93bb2fe44e246218c420dd22f7c89f111e17ba11ecb2f114e08f23dfcb2b15da189442e86ff0f7d25de74f897688b3157c22c49db93ae374a095ccf5025633ca094c129136a04ba4ecc0ff0b81275e2bb8db493ab280c49249ad935a10a24ddc00508ed26e64278394822b045459349b78ede06224d8c0d90162031c08c49af84b23d9a22cc459062a114a4d6c8990c6526ae102809a935339a45978e7f0af60562335ce931d2a19ac388484d91461f722f6c5c50fe9039e07385ec8ff325dc42687f8934f3a1c30b499f855e07dc14544218d4210cc6e9441b9dca3b9c20d8421167d1c9659a853f0e4925f60cf818692d337b41194423965a158c0fc866c883b108c20e49639b0225ca304c5250a410b0630482c08c2f3a744bb45fd8c2e17f23d2c1db0d990c460fe81ff03050b063d487a483272cb405d8192848f0e1418841ed971e091a0b3cb2b03da059c16048bb886e36a244cc4370c5921c67728ee70eca10722c0c61912f90e662c083988c7318d4449863890d739cc743441d935e1072421c963049120d6743879b9db21d1674e89771d891c4e12a82488df31d440a446f18d9a293a368c269000a06c2350cda91b66210c6de89688d033b643f546379bd2087a301c4371b5236f22f5c04d11322c9a2eac09700ad163629a852509d5154e2a984288293052443545859ede297c7b845698f061b8c2dd45678d323dd2278c569030512ce018802c88a70ee422280c50879045604b8114854f27a446c846e834f0a9c22981a6894f02ec14a858c829716fc0a5425f8c6e15ec31c41798a6e05be292851c82b318d431c40e382de056421740858f4e1ea40c2406f9b92097c6e5405b84fe016c140403d81c61944071864709662ca425b8b05166a0d6425884a7096a2cb414181f9010a0a041468297052a1b0c59984ed0a4a14ac54c89cf0c96193c38f82770a46139c4de8b3302f218342f1869b028201bc01e85ea82f306244478179085d136602685d4817f02fc2b38ed10aea190226ac16309e1119e23383990a0e1602268c5cf0d1d129615980d104fd0f263508b2a81c72c1407143a18b5e1a9c28f435787721114378434f8c0e08ba16dc98505b50a762d4813885331be416c427796521c7c54c85b084db161c0c485c30b0905161dc829c81e70ab4146828681d7) (ReplayFast.packedGroup 6 0x244e55389128f4b1e64357c6cd147d06060c086af0f4929a60ce812f04f229a24e4c9c913b920e629f883887770eec59a4af7966a1fdc28a8b2b0dfe2a3a57acb350a7e0eda4ddcb270d9a1e944dd48d191a22cd2494cb350fee2ebc1db491985f61b12338c145166917762e2891883af24cc2ee8b3082ef227c494817703ad0f1e27683c7113517764a289490e4d022e0458b2a8803274c20040e581ca1772337c6710cde124a2dccb290b6a16e2579cb350a820eda43ec87d16512bc6366891c958b06142358ac495df139400443d7966201f429583d68ba716845ee85d28ebf1b9c3af4aeb90b2248222ecaa712dd101e59785cf08b906d647181b4820f041c2034ae783a622b22bcc12f0af2040c0c4429989360a1212ec731053101be037825c8bff2c9c4f98848877714fc1dd41318bfe04c41be4ab7964e197c4f7812e875b0eb455b85f695bb06242c780e50ef52b6659485b50eed09762bb84711656000c12e818695af2ccc501857c95ab170c3c382a492b72ca44ad873e95a7183c2f34acd84460ae43a94337809a011c19b4815966a1524576851d040a2caa3d9c61d132a2632269c0c30062205221fc22f087e249204ec1f90f65023604e808d09a6117a450c71f154e24923d7c18511421eba565caab0ef11cfe594871f0b1e1cfa08ac2b302292b1641882d69583062439d880b03f214ca442c48b0309156603e888488cb11942ac491992320b8a55ecb330dce2a640ba479b954e161a122cb2704460ac43cd859283db07b412246cb84460ae43654a9787ca3bba0c9cb2d086e2e240c94a01966a28042754a938e3e201a482c5490a7e24142154a8f8a9214fc4744a8d966a11cc2ad872494df14d453747c7964a273c3038a8682871f1c5944137828604dc2fb4a7f818e02cc0b88477164d1d5e219875716551cd6593864513da0dd2089c04d0b9e1cd40894337866e2cba4ebc1ab037635424cfc9d7043d147e28f8b288daf0a344cf439d814e1b5a100c2011659090e121839c902b004440a478f8f1e2cd2229c55f08a51fc641b87f083ff07fc54b46d3940e1b4a49bcaab126d0b5e50382d694c329fc597493995262cba0b7c16f166921264248b268087010c59747078e0e2cd21b5c36b1669207640e8b349077031441d490f96162cb2324c0c70c91200e4018b30876f2cd41db85148bf317e459543ff876a0ffa296c3bd0a5910ee1c98a8c81d724e407541c183823b9221cca61165101ee03d83d8886b1c7c27f431b863e0c6c5858b2c86370c545978aab087210d421d88e506362c143fb8a1b16662a3c11182b305622c9c2e789ef0e42243c4e1812e951f2aac54787390e6609fa547ca8f15322ca255dc6cd0312227c4084ab983d20bac598849103f2263a43ec83710f90f7606e83dc87af0f5c5984ab783e615245608514956b067c1934ab38dc60712558cacf15aa2d0253bca77164929d641f870491872a641b942f385d20bca44bc2a9106e166a3f8c2a913250706773876503811f8606380b1154e230a1ebc2eb07ad1bbe59488410fe11b5e37786d684030acc100827e89c701cc3f04379965e138c0258379112d22f659488370e36148a43ecb290e3616c2388c711165d08c61188b2a901f14f453a462790fa060a1ffc0730c4d015e00b80110522150c1ff4029964e034422d83b916560acc45e880f012e00a40338057030d22ae14a852b03f222aa442c1f90a56016243cc563160a145a403ca0310f10b5e442880680cb2cbc032838505ad1a5e55688e88a0f1a5c2834aaf872627a4202462b9de20f0a077cb25089e00c4077434181ce0d02170c2e1030a0cc43154aa985da24aa1bccba706f12a8e59a853f08f61462296c47d0a592a7e03d804507c121e65538924902b063c43c43d9966220541ec44119b4e07ec6e184108b6f2ab42db49f7965e27a446c88a70add25760d7895c8c6719144fb41df809a173c0ef439d844219546b689631b520e74319821e95372c9c36687a50b8a15e24ebc54d13ad152e6da854a8da7228c3694a97801a09ec03a85d692db162c59440cb8746032a488cb2d0cc2080448847c9965e229c4f9856e8c632cd42ae8726886f2cb414a81eb0f9110866648b25164e337c0b88262843f088432a8d6d12c615ac21b84211b3e153410f896d0c612a563f384a6826721d409946b98d722cca549c46103bd2a464d4863a951b074c47e859e95132ccc447892c950f13144314a7f870a29fa542cb331532280c4f14a8387a219fa2a8c1f1009d123e3038862834f15440d3438b96661b74504848e84c30e141c5826093c72ccc3718a5d09ed1cde57682cd13c617ba156c60f0fa9099e156873684c3099c1304573809615ca53fc2f50701282e5038a0a8d7733d435d8cf294f31e1c2dd46b995b61ae23cdc62516550dce59986cd0b82253c1b946b996662a7435c426b87861e6c777426784d6099c0c345f5893212fa0b7c47302dd147e2d7851f020217d253bc705090a18344314a758a6e12ea538c625059a227c576898c8f831f040c24a6f8a762cfa536c3f507e2167a534c04d10411e9652b8a590f49117e29d845e87a70134025859287970f4c1e5851694c7272c23589c4907b369c41e8636834f130c0d34a618ada162c4b1484990ae0872034c55d01762122032c06500d206da021c043149f))) (q (ReplayFast.packedGroup 6 0x11fc000850f16122cb4069820116772cac59ccae512ed252e05480ab11a9141e283894a8eb32cb405d875885132cb41448b890b3519ae335857b165d2c6651c8ab50cf92bbe110830f1aa52b8e087859e95b3162c4ba88988c5b35943164ab992da226247cc92f11f22ad62318e8694d30c640c141e5964e011c0f24833855220cc1404a5b8446216413f4a4d965e0e1c22a838092c724f442583ba90e71b9c599474f966203ec24942218442258c439874f0ad513fe28a8b33143613fa519c4ed159213aa518c5490a82294a50bc93112da2262415c9d1123618dc31ac43312690c6e6a881a881970c6c00084410195012e02587748ae70e9c29f83110c690df6413882b06f90f4e2b983d2899b160c2c740cf965e033c2668182941715040f8863493af210456c49d58b5a1dda4cfc56b1131250e4f489471319176640585d8926b36cc44c4919965636d42198dbd1489101e593865f080d06a60d4896310e61d3c4ba462d915e35b4439830f1aa625d212acb291aa2162c5184241848209520e8c56d0c5a099430481d0920f29a45974895814e225247ccea311f1237675189068cfb3a8c33e47979d42241a33bc7970ced20563cb8e8c8f271e4c33b47c78f263a32119cdd5046518de6ea86368f6b275c6d547af93ae36b2005c9d7001506ae0d58daa8c5b06ac6d6456d8356002a0a1c1430c590886110856c8cab088432a41a9835215b2031c06100c62ae227cc64509f101ee03d8b3084bb021412e422d845a2cd232cc0ab14b502362a18a16810f021c04641c38f6e1ed40e1451f91aa1eba1e7c6590f8d090e121899e8323147c59241518322054218ac645079d02f618a80bc89c72a944ea44d3949a2cb2232c2bd08c90ea65718814822b045459342458572091218cc31909a50e76055839c84570ea42714209966a150c10483bf0455232e1158b34916724d45054407880e2c9a16bc8cb12860b5a1abc55b06ad0956132825483a325a40e8425584aa074227ec8dd09f922be0d4865489fb172c27e4439961610e2304cb2b1b6615dc46f44399aa206ec0d58de1042e22bc3048439035233745868436915f002c6d68264874b0e9448c46678b8622ba304cdb31656002c33382650aee367c6d5454d8a6a182226fc54d09bd1af667a86bd19e51de6556877e83ff004c0ff454b96322cba234caad0ef2161c0c442c3858611a457744df9466152a00fc01f0256137c2a345078c7a22ca1ccc50707312a5e49e83c0840f2cd413d872683032cb42e6881b0d962c9405d820682bf06041ca415182a2057c23f814c94cf2ccc56d8a66934f2ad459a457f97ae15fa4ccc9991669252e75e8b310c7a2a5a462cb2d01761e42072c0e50add22a659285b502711fe64d387f90c2d1b4e462894b0da5212e42588a916692a56197865104fd1b6e59a83b910d109760c286db04b925de37f8696828b005c0078013166a12640a246358a5618d2153c933054d18d62b184730a4113862ae8a94888b185c4bb84630c69016603e8058817b111405e400988d2138400443d787ae2cc259bcb3107ae0c42591c0010fcd278659389ed04391bce59a852b0de527264f089c89643280c27f492795da249a078cb2500fa113c14a80f0963f11cc2ae8b1e8c4318845934b1f83f220e258ec77917be1dfa58dc2a91066166a048c0c901212c5e2a48ae3076d224e67a8cf3003e0494449480b9016096c59549a59dca26947734839874e20e2587cb291532071255ac47315e52aa673f8b2f0af619ea4a4c7c51041241652b82be87af113c1eb48958d9a1b54482409d813a2cb22f0c5c30bc11c26596856511290f3e42e83ce864b2cbc17d83250b3d0f3e2e789ef0e11007600e8aa8861f35942c58b1684ab10444b44231960a2cd2116c93312922cc4295822b89d62edc187407b85ee01ec0c3408f89da2b2436140399656023c01c824a80ab2cac00d82550462015411583cf045911e600b8011166a11e41494027804e2c3a0e0cab503811a8659788a7155a1a8233cc3a70306082c27146778cee19e42318e8a9633012c26e859e94b72cbc4f788a311aa15ba45bcaad116d015e230809705f6015a2b5c2210ad513e659785cf10ba27bc46c870909f11a8e31289f30d45223628c8b308ba72ccc4468a5b0ba51006418840092fb007c095897d0a8d21364268b2e962f35b44b140b5964e02d451181848ba7174c599448f964a273c325848e8bab17545954b158c8a3322589cb35075e21a2471c8e309f90b9e18e82e69623286c23988109087214c1b4404f809e210a551c199033612f40f74a178772285a195cb3f14be0caa535c2ab056a2cfa2cec59d1665299e5998a070f5529360f58207852a166a0a2cb350ab6081c0a2442f966224cc2174a4b949a300c525464d939e193246fcdc11bad146659a853f074e146245fca6714d62d02368c12b0da11bce59a83a71545101637988be843b2c9c42e821c80a30cbc49988de807300e40288404961f00942cf4af594062a9c528487b955621ea313c2910c4d222e24c8364858f2cc41d3852b07b1083e44582c7041d154e6cf84330aa514c60568530903b2a140c443ab966a207457a853f166214544e783ab13b906e613c81b89607239418b87dc95f327344e38366930f1b3452a4531815e261a226c44d0a610f2659585430791) (q (ReplayFast.packedGroup 6 0x2c9c4f786450b9e2ab459a86ff062a21743b788d10e0e2a3c0518a1b0a9222744c284fa84a32cd45948aad165a15740fc852b0dfe234404d8707074e2a3c2048a1b08fa11fc2a487e701a610ac13f82230e3e1cf437c8a1503c62bf458088ef11f61e1438b89fa84232cc45828b2d163e2cd20b5c66d0506034c180816b0422094201ccb290b1635446b28cc7164a086401c85471cd21b8c3c18a9d0b71086673e8b2f11860862367cb2f12ce2c9a359c48308951ac640d88848917151c0a1433389160cca264c76d0991196e2ca8b268c731fac31587650c7218ea2cac6ff155a173c42e834c86670ccc0c245679b3e24c436884de89c71954577407380e62c1459a42e5960a2cd2039c07316510ae649984e281b727bc322898880e72c2c5968073040a242c1f68b3280e72cac182807311922c2c5968b3314061b9c56d8a990f5613dc56b8a5714b207a41608b010f462374117868d06e61acc0c58619052a159c0ca8afd0aba1d6409a80db0c321a3411783050f4627bc15c85cb0f3e1fd457e86b110c1036e5698b2f1346137418b852d10c2082c458865b0c3204d441e859513ca036c17287f28cb711fc25f456796561864160822f060a220c5808a5914ae2c8457e8a37147604d42fb8ad3134621822a2c9ed0cb5140e4f6893314e1138e57687b288f718ec2b342b9860a1a343d188f880e72c2c0398b2d040a242c1f68b3280e72c144a58a1b16162cb45998a9900e615744504073966214ac5858b2d05720c645998b3112960e9c1f6847d08fe082c03984ea87db2a6454940739662113c24d8a690a8a01cc1f683da887f3ddc76289510ce90ae64a58a1b16162cb45978aa5166625142b18971057211f423f88b085732c2c5968b2f154a2ccc4a58a1b128a23642b189711052088c46489ef16562c0454c84e315fa1cac281843f16162cb45978aa51666252c50d89450ac625c441482b915fa088c46489ef16562c0445186cf065e030c060891908f628fa367cb0b0fb510fe21f80850d9d25c658581f91659252e5828b0b165a252c2ae8b3314062a64450494b96622c2c4688b2c928b06544ae491994b2295c41e8a9a91f3172c0da41db83b6062241ec6191079237618287c1910608bc3e048959eee14ba430c85110c22d023d5cb33141a1eaa33ac52f112907062c281c10ce922562ee8894873b0e740c447c18f461f02464cb2716162cb405d82b9165223242ae88dd052a0be246ecb33154e280c4ae48c996162cb459380bb05720c223d9c8a713d21eca0c7c18f10510e6e51c8b19081a0e6a44ac353034919ae76c866b0e891c760d48d508d133d4c34446939cfa2cbc33d8a350f25096612c8f688897112c349468988963da232ccedf1de9194e76e86888adb3b7477a42658ada0992005c00b04c917767d4865286a73ea41a9459780fe165a0c0c71d0301141e50d85068147028c44a457f874617ca287c5dd165d0c8e1918b30894b1294596422d928a08b2044c0a90cb1021e0448086874b143c59a41fd8afe2cb20f6c1ed165505460fe815086270c4c1d24319801a0c62237c46f11190f461e8868285c30b845974871964e27b4464451f83d2147a424cb270cbe2122351c5c50d4e1a8a161c53d05850a3e520828e816b2c9c4f780b48d3b2ae4498462f999218ba2b3c6410acd1a16768869d0d0a3b723cbcaa7044d1a163cb8ab511b913be27789a50d091b2667a86c919e51e3667a8cf302561b2443846858f1a0e3a20ecee51dce224c335841c8a1339f45978509081a1a12446ce7d165e245c44647f99ce63a1c3fc48c3946a1a1245dcdcb101637221cbc02300420e5a335c0ad015e19aa449c01900360e5a446c92f146a1802443cb3103fa09ec59b43d9882a0f621d6c619075920f609a85988f8f1b34489479d888a3b123aacb331406230a367c61f0d9d1c5638a857714891d0651985c08e2b22ec48c46f18c2e2372237c91708dd180673886008da722ec4e846b795a21702300c81511f117ce18f84410d6d175e2bd89708aa32cac04b85430aa1158610484988a272cd429f84730c01144616484be86f32cbc181846106f1143e0f883708a1b2c2c6f042ad96621d5415645099cd225b410c450788e61bc459944b9875e11044d044a9965636d421989ac88df15ec4974429886620f21e6c43312350f0e28383c286c316cc3a043318aea3b4476c432380fa1e7217bc22310aa092a170caa513ed055e73887c680970134025415589da2b6c564888c819708343f340398ad622644988e7d165e0564449821880532cac1028b2700520acc22d8038815725b421440939ce61582017c02f16122cb2017c02f0156024c4438b3281572c7c5984093965e029405480ab05c100be065802f0125032e59780a5015202ac170409382ae055459788a3143a2ab40498b2b0ac62ccc2f983651661024e5728360805f2cbc55680a9005e2c9c2e78658805f11fc000802f01a62c24596402f966602ac052856308fe0c8c1988b2f11462ce4595850d0a221b1c59880cb0da61c542898509005e1b1c59880ab014a0cc4451894b00020bdc34f80930bae0f34557846f157e2cb434b897709710bde5848b2d0fce0d6c59d402f87be2c2459984730a1e14342898b2d16722cac2ea835b05ee12a401744b98e020f22191cb33165e11cc19184b91146) (ReplayFast.packedGroup 6 0x14ba379cb0b16591a6636982328d270e9c28941d58486137c73981d48d0715745238b2c8a0702c406c850288273de4209452f9ef214ba2eecf770bb919fe7aa8f628cfb3d4c34c46759ce62052329ca390ca5199e33e86528c2f19f43414445888a3b1a12fc6171d8d086612f82188c93246459345a9907a2c9a10ac215165909de353827681b7036c59340878aae021a128c55f04a115162a28b268923124459345a392d2090434944259652193c2124087857a021a0ffc1990fce034c0ff42ff88e614fc1d382ff1331139e20486f2884b16a4212881881230ed4048439d8c0a2cc449989cf165221043088adb0cce2a642d1889b09ce192404281850f420e722dfc67f1649168e5988adb12fd07067bb81c0836b168c2df81b482d705ac59841dd96522cc454c8adb03b90b3e420867483bb2cc430881dd06960b3a364c8970a451a1e026843a8b93172410e468593ce19fa333cb291082199a33fc5a90e4513363c287890999085659581eb0496085414446758f0e16bc3af46678e5621ba32acaed0a1118fe37b8aed14ba2a94501879483cb07945934635965621545018733028d18263228769152912962528b26828f2a9c0a345f984462a5222fc2bb08bd17ce595861d0ffe17e22f6c70d0c1117864eb8b288b730f9433245819aca15aa2bfc8a511d1159e40587608a13297434344fd8f32208a27dc633164d13e659389ed0e5113be2a48b10804311f423f84ee8033006401042639aa225b4131433386661f5a277c7e706b72cb4069835a89ab0aa441b866c80432cac010825717021352264cb250c8620dc1d040f381e62cb20b1cb2b056207ac0b144b9965a034c3c8427d84fa110421e44918c861242252c6a70bd9124642b85808287331c2b58d9f0442369c6de814284b30a3412c443f9b3e35441108da7047610fa245c6ff10ba199a21fcd9f105625b20a1c899087d04ae6cf8cdf0352369c6de8b27198e122c48d8637000a09a4095814280f70e9c03d43fd87fa0fdc275448b8352369c6638b251b7a246c31b88bb091511ee596855d0f21079606681e4887f337c5938cc7164a276c2f9821e83c32cac6da843303c2276a1e0c6a70f0e17821d5c8a510210e6e38d81af05050dc630d837486df0594469430795aa13ec1a542778a06131212cc2970f89094606884b8842306b446341e19aca1e7a0a2c48109de078208ccd9f0232285a04dc36f0136212c5138b30823322ec43a880880732c1459a8563007204645938b2f0b9e0b8208cc145160a2cbc5998039023216dc5858b29165a0844592876f13d224cc4e78b3508e62ca40fc83bb163e11e450883ab077e260419787e706b209da0b5c997031104665858b05028a08445998039165e2c9459a8b2911b2273c38f8aab16562cb40fc83c906e21c043bf816b151a04620b5cb2b166a28a425e83c0828b2ccc252403996662c940a284a5007212445934039965e08445828b3516162cb40fc8b33060e129473e8cc70caa367c0d584e3082237844b48da71aca35442b58b290b1620ac48b82410d260e6c5928efb028a3d2c7688aab0ede1c7c27c8cdf04a214fc23c83bb08e62c7c1df8a110d863aec3f3888d02d619b432985b91b660aa4109839f04e6226413b8dc90ace12043fc8ec51db21fac7a982590d662ca47a5848314063ddc5448675007211ea128cb2f15562c94183814516521c7c27c8cdf0ede08445828b0b1666129473e8cc70caa367c0d584e3082237844b48da71aca35442b5858b1056245c120869307363bec7a58ed11ebe28f42418a850a8e120426f867f1ce61fe41cf86850d2209441398ebb11b610fa252c3ed165112465978aab151613e2183c14504222c145858b33165a2cbc5948307151a1bfc2ca8b2701a215fc2fd8118860f2cbc5018a99126d046659289cf155a280c5428119137e270c30684930282218a0a2ced1160a2c2c5968b351656150c3838ebb1cfa37846b28cc71aa215ac6cf8b290b1612a42718da71b6a36f4219891b164a2cbc1088b330ff23b1476c81451df619540d5841112d2245c739868504e6206c1208693073622343298f4b073e273c0fc8aab11b20c1c1e084731ebe120c54288db08963ddc33a8f751ec63d4c3f5862b1012120431d85d50d923374284416b812e05aa1e0cb351656150c59681f90d860f04387872f077a0efc59387e7012e0acc336821304950c1e594871f164a273c21a84ff1436139c50789411422181c2478813092205cc0a08a210b1e2c3a0a2cb0516162cb459a8b2b0a862ccc5928211077200a45948b2f0b9e1c2c0fc8aab0ce2286c54c871f09fa249425e814508fa129433089ef14b62a24264863f060d17f607d85fc8467291431a823286bf2ab41af479f965235442c5899e8f1b1fe4762476f95561c7c58e45fb8b8e1bfc3bc876d0e7217ea3b6caad0dfe0d323b2c6ff0da11d66556876c8da312142154565965a15940cd80d7050517ce36486d089a3088c26845b999be2c9c6638b250e9615b476c8ec50ff21e3426f416b965a0acc0f5816a89f7088c44b4211961608420e0c1c10ce90e8e1d185650be50c567aa82588423084459983ed16510c0621a8b2884232cb45828b3516662cc45978b250aba08445568301166608445978b31160a2c9412883a516550c0659385cf01120c041d28b2a8603))))) (q (q (q (ReplayFast.packedGroup 6 0xd0418241398072012425e85151362152448088f111fa10ac368876d0c2626e204dcb0b165901ee2ef836680932c94306881b155a2ccc36389cf09aa009c54a89e7137a08dc2668492804f2c9430689cf16661cbc43181390dba050407d866e804b2ca40128b25164e191400c8b330ec21bcc5018195004e2cbc18b84dd00f600945928b2900321bcc3b08027165e137422f8317032a2c9c5808b33140619144e78b0b0db22bf40798049074e2c7c0b1847d08fe12ac582809b0f4e16343aa8acf12b225944ee88630d522a84357849704b211343e24163874e1bcc582872680932ca400c8025004e2cbc3b08b25164e2ccc4e786450db22a1418b84dd0de60654501816308fe11cc582809b0eaa1b340c484ed02ce0ee44a0829113ba012421d8a7b147d059e3b08b331406232c2a4879682c71d8459286f3032a2cbc58580f316662bf44e786450db22a1426e845f062e2c045018a99142212fc3aa894f09860e84333883f160a1b0c29284bb0f8a06844108395009a13dc2d088e30dba25544af881280f72cc429583a700f612ac582836b0b1a058c59380ad0162122a0b1c167072605cc5988b2f08be01d416383eb07020964585816282e72204024843b0fc9059e59887410ec22c7c5018b27164a1bfc42e8aa709f901ee59883a70a561d84597831709ba010c22f81950e4e12fc2a68b070982130c07987c5167e03744108455088e0124530807a82c7113407987c480f71fec0a8807a81371d8423f847d164a2ccc57e8b270e0a2a144e78b0114062a64379864501620e8433383cf055220fc1ac807f0cc2026c4f2839509ee03fc36e82250f8213b44ce409b964a273c5938a850162199c5998a990c8a16f44ee80fb12aa255c1c540278ec22c943798b2716022ccc501864513de2a9425280271666280c54c8b250c8a1d844e786d906e61e742398a10804f2cc458f8a3d0e82142416d87bb098a21443fa8773085623a438b88ef0cce2bf409e89fa804b2c94593864500320094598852b074e2ca40138b0509d615243b0847314362c9c2ca8b2f062e217437f8b25154e1c7c2e884b10fca1be4026843b0f31009e0128b31074e14ac43c4025804e0ee44a08b2700322ca42ca8b2f164a273c32286d910ba1bfc0128b25164e006459489cf0c8a1b6442e86ff16662844553834d0b861d52012c761062e2a9c38f85d113ba12c456a8024804f2c9c00c8b29164a273c322885d0dfe1b6459987611532280c38f875f15aa2a243e584ed0776232c2a4878c804b013421d85068033006401287611656150c0b385511616150c4c984b904260ef423e8520804b2cac00c80970ec2009459883a506ca11f423f8b09165a07fc1ad402580322ca45828b33004a2cac02b876116162cac04b8543165a0acc1258027077e1f9c336835b042611fc3614027965a150c3fb84eb08fe084c4a640258ec22cac1d28b25139e025c2a18b2f00721b1c40d861115b6210437380270e360db42f28685053e05cc1568024804f2cac04b8543165a0acc12582150436033406484990d85009617b8468803300645858b2c80332cac3b0801916622c141d240199656150c01280190ec22c9c5948b25139e191436c87f10742058c59980270412009459585430ec22c9c5948b250c8a009c3f883a101350826597831709ba09e43aa882109da2844024856081372c944e786450db21d5446c84ed0db6026a013cb25139e2c9c32286d916661d8459587f107422b1c3aa402596561c1c5948b270f5e00e45988b25139e1d8418b86451656150c5998aa70e3e2bf415084ed158e1c2c5088acf04121b6c4a084bd096212644cd89dd072627944f8836708921c04264825716560094013882107e61c4c13c44c986b2296c49184d905490a86542871f154e2ccc5018a99164a19144e786d90ec21d544a783a109921e1c56a83cf0552112411187010df60a1c1508b230f811ebe5938b2b0ec22ca43d78b0507491ebe5998b251082191459889cf15b60e8436c875483930d4c3f581c911291a1659289cf12761a1407d47a98e3e2a9c55e826c8f4311f423f84bd06b50b06160821110b51e7e3a5856d023228b2005c7b500150c6e18d87ae8f3b2a9451e881c8f1b2a9c501810d0ebd1d8659983ed16511d7e55386d90e3e09b231bc9cf126627721e6c6d3079a24d431b4397872e224c134475b95da1e6c422891284232a9c10847418a922b941b543c18b5e0f022c3cebb0b0d18ae73f8ed11cd22cac2198db5123620d43154707960a2c3459a85430e0d18ae76887eb0c5604645484733954e2c94501896f0fc21fb2106cb2d041a032413f46a1965e27a435041e585660792382cb2510822bf43738a9914062c0432289cf15b60b0418286d90e0a1f3a2e4c5c9164d16f659386a70b7a1fd2397cb33164a273c53b84f68e572ccc51887408dc30d4c58681a48d1b2c9c35283708127024c3ce4667964a1914543463996662b6c3aa45bf8c2e1d6c3334305860a2c944e789e70b7e1a322f1c6e7161d0d065928b31139e184449f85e302e62c9442086110f520d0437087fd0fa90d0659289cf0c960d0424745878c7202cc2c347299cfa1e3231ccebb16621fac51785879cfa18e4597451b8a362f142c346c984461b22391cb2915321c7c46b470d8f8a0e0a37bcb290b1e2acc0c4452f9eea) (q (ReplayFast.packedGroup 6 0x8da141c0bb166a1574468807d03f2115a135c7e70501098606080c31076212c3744257964e27bc50c4251966a14ac0fc8a008497337431641bf837e2caa11ec85d119907966f081e4846f36cc5958d651aa217843174201953a1b9c10081d912b508562be81e90a5a050448642098b6629e2100cb2b0c3a1efc37f82d715da2c9c44485f3017607cc0428b1b13a9079648d813083872cac42e86e705de070c0428a070f61078e38f8aa70a35045e2b18b05166903b659381e501760acc314805705ba045c076861483bb25d445a856a838724241778549142506fe42e83ac835b0d8459441a1909e0da20b3c1671669064676883e50d0105ce59380bb03ca08020b3c90d03f2066c0cc86568283066c0cc8678826318b46b28b291aa2162c4ba8602820f1994198865881fb02ec19781bf164d025666e8d5112ea22644b6402d812a03f40168b3281fb001c04a8b25073a2cca016c02d05ca1d8458f80fc819f12844904095965604c4016c2e5005a2c9c5828b0b0ec215740f587a10a860eda016cb290e3e1d8400382e50aba07ac0678b05134e08f459286451666280c2f186ef020e0254048814108fa11fc25e802d093105063c28b3315322c9457e8a03000e0b943b088730c8a27b42ae81d713ba272458087170d6e0d9a016c0d30059033e003823d05ca1d842ae81eb075e0b4c1288a0b164a001c4f686451666033a098c00711822cc44998b25139e2ca442081dd166504661118920820f2c94594887316661c7c5878a99059e2a9c57e8007164e27b434680cf0d9a2fd45748adf0e560d9c42583af139103f62598aa7000e2c0437f8b2515fa280c3028aed13be2bd443689e710b606b452b8485036a208c39d860b0c3a17dc2f3884f06c5037652e8404819f001c592868d000e2c9450187e10e45027e3ef8006813716dc595405b9d761e7c598404b8fce0cd2003c007160a2cd2021c11904d6009e1cb869c804b3aec3948ed90b0d001e2b18006803325b41e64007800e07e45858b2c800f00640128761000e11f423f8b0b0971001e0038b31074e14ac43c40198032001c0128b3316522c2c37f8b310e820e9c2958761165a2c7c204807b004e2cbc18b8461008611f423f84990fce034c023866d0506016c0168329052e0af419f833b07120f72021cb2f08c21d8418b8b2d08122c7c1d3852b0a421534189853b0fce19b45538297051a0964524832903a601340238801069a060c04f8223020e0b72013cb2d00f610243b086ff0e822c94556881b0d2e228c01386ff0d2e228c2158b250d62026c32585af0ef2171c0d7876d09aa217c42787170bd22bec3b24027874a22040cd80cd0bf60a0c3dd822302621db404289010071001e012801916661d840138b2f062e11840038379049e13741658b0b03a60bec17a8043070e0e2459684b9032a117c0a8847f01e619b437f8187052e096420c826114de149419586c315ca292a003c027004a001c00c8b3316161d041d386ff165e11843b08317165a102458f807b00962a9c26784db11d2074c067847d08fe12bc24c80d30cda011c02d8297065203743e285350805033e5968b0511a1012e1d3807b0ec22c7c2048741165e1184025847d08fe2b9c067404b960a2342003cb0b1652009c59289cf004a00645998761165a001c1df83bd12821f9c33684d5160a012c460852301f9012e59283bf0ec20ef43f384d5166623042918761175e11941468297077e0ef43f389410dfe2cbc23083171666280c553804b08fe11cc2828499019e011c0e983e3104228fc1c3838904c20caa025c761165e2ccc54c8317164a273c50886c306e614943068259092620840a0804b0bf2218a0b1c46f125e0f343d68d9f0d7239a207ecb330ec22c945018a99096200f450881e904060dca003cb290e3e2c145998a030ec2001c2588761004e2cbc0038aa7077616345948025165a006437f84611666145457b854903a6294452c8761165e136c2678aa7165a1bfc18b8afd096e19b412c8877065a0684026804b0ef6217c1b340079666280c3b08163097a1d8401280270776163459480190d86145429485490a762cb437f8b2f08c21d8418b8aa7115a074c526859f07022004026826104b20abc3bd859b0f1603f40034163804a009c2c68b2d00321bfc5948b330cda0a5c146816314061d845978317097e145426087e514de074c52641638ec22cb4597831708fa11fc069828304460af412c8821009a174209ccb2f0082293a013cb0b004d039e09385fd0309012659288370b5e064423686ea804f01245998b25004a1d845968791032a2ca419780cd0192135424c8a11004d026e592881b0dfe2b94199402796522ccc3638b25139e280c54c8a8515fa2a2458288d1004e2ca45928191069e039a013cb0103120a74013407b94362814393404981362ccc00c8025160a230455686c70ec2012429583a708121d0458f88d1074a220425e80cd00f6070c31a407b94061bfc2158a59155a28f44bb8b0516022c944e782831652088c3658afd03c611a450a88fb11de1b4403d404980322c0401288c11666280c556876102720efc1de87e716521dbc54c8afd02c628442398a3d00921e720b1ca8900920dca09cc019004a2c145948aad16661d841dd8a3d1602230450186ff0d8e2c944e7876f15322bf43ce813915b6) (ReplayFast.packedGroup 6 0x2ccc059c0b3018e05aa0e1cb0b1659059e0038b2b15da27f4593868b164a190c0b18b3313da059c2e486cd0daa0eac09341c196622ccc0038b2513f226020dfcb2b03e22ccc00386cd0312153c0b941bd96660dcc3668a310e1506e65998007164a17bc4c081890a02247c55841a5800e2bb45998a03164a2a9c45687330d0e27d2075c007164e27cc592864316662bb407584a50bfe12442e586d50a121eec47985ee83231a340a94173923a28c41264021965a1574010411381ea09cc3a288db0225022646d808882cf001c5928b2710b213e20b2c2230a8a2caa0b1c007164a2c9c3218aea805b2c2c596802c82ab031c0598007164a13144b941539576001a0a3c93314c505062378463125d02e66b280b8811317743b18088826b280c3e341158bba02262978088811f2ccc7a58483011d044e2ee8ed9039201ca055c02916162cb2046ca0314a902261a98073822e0692014c1170051013e05088b8805f21ac2bd8744805300a40278459160a2cd2014cb29005e01cc5948b2f009e23640148595164e0d5c118402f965e2aac46c871f16422cca014cb2b03d6013c5958b29165e2aac38f81410772150c0a38b2f0226013c0a083b91656150c0148b2913de2cac2a18b2f1556013c0628115011a022459780730616013c5558115011a227401780ab044604d2044c6710db62ccc25e84ed0dce20cc1c88088828f2c1427f4141960a2cd208ac7dd0ade2c9c026845b0229044e0278b2b165e031450f8b2708b6025c08982e08237081415b40ab8e3627042034089965e01cc59385cf069a1c042188b2b01121e8c084870309ea2354124811b015504d602780c509a504c609a81da809f2c140274129845609aa084cb2f13de173c42687dd113a0422017cb2f13de173c01781098f462cbc17187590af103b62d287d881bf157448680b70fcd013e585804e81bb2cd41ff8499040a157427080170cad032e023825281732ca46a88ad88157042414f408f8ec6177429786e0810b18742fb406f93ce1932027c04f165101ae1df848c809f013c1f68b32809f2cd4027847d08fe157425e81f91161013e59a804f0aba01ac102892880d7013c0428b350aba1efc0b38b26809f2ca459986e716622b6c54c8a030b82297c027806b15ae07a4447848300e62a9c5428f4b0e3e2cd40478b2b040a36d42c5857b062e021449985751d7639a421c855d1bc23bec6b285430fee0ef41df83f507ce1f9c123882902e601bc11182b300f211dc1368ad519ba33240ce89950c1e04a4316831b026206cc4708e7f1aa207ec38a891b06aa19ec07a87ad0156058c0c386170e8a26a41cf86650c7a09cc3f5844b0d1206441b78f5e811f02145988b3315b61b9c54c87ab00e612cc57e8b010e3e24cc37f8ad7154e280c0d0888f0b82296452b82d1057e0b544ee84930c1e037a027cb29165e023c5958b350aba08143fb83bd077e1f9c41482b3164e173c111808507ee150c361871f1556086c027408f965202145978b31166a1a840398595164e02ec37f8aad05722bb459986e701ba2b6c3638a03053609740c48623163a222414a873905f102160768b35074e05541898b3300e62ca42ae87f71656280c042819b0282032c4cc8b27011e152442e89090f510216039806b02aa03b45948b350aba0e9c3fb8b2b06262ccc5018aa715321c7c37f8873017206f417f820b133220a457b808f0a92088c2858ad7028e17440a980850b9a083a076cb29166a0554039855d01da066c0cc82910fee2cac5988b3315322b6c3738a6715ae0b040f48b27016e13c2076c0730e3e3aec59881550af60c5c768806b1cd210e459a855d1bc23bec5538b331e962a1454c8adb0dce280c24185c10536297c0de8b2b1b6a08140768543152e20a411182b315aa1ea466e848108e2067418d88df12d21e4c541839f025239fc3d6892f0e9609cc2258131123603d43a28ed90fd61a242ee81a506a614bc3b18f5f09ae0c0c521849f069a05940dc412993de173c09441bd96661b9c54c8a6700e61574160890d164d02e605c85eb04a5055659a855d11a22ca45978b350aba01cc0aa82050fee0ef41df87e71052088c1598b2713de236438f8aab0d9e0cbc14a8334835b2cbc59385cf13de239458185db113a15e20aacb2b16661b9c5988b2f166a15740398595155a1bfc59380bb15fa1c7c3b784b3153218e45808a03034213dc3078a5914ae0b442c1874f0b9a1b2c184406b919e2ca41508b3102aa2ccc59a820510e61574494806b1356286c23e847f0fce06f424d883311d61dda0aac2a1166205545998a9d16562cd42ae80dd1406174c0d683a708fa11fc25e895b03822c9c24a81c2835b2ccc54e8a030ba62cac06e86ff0aba0c4c1d381ad12b61cec0df8b270282085405c820b011d070605c8678832316140e04155965e01cc5958b331e96103473e85771b662cd41508b311d7a15746f08efb0b2a03742418a0302aa337c1f283a704023d7c457862d063607942f68ed103a225a433d888d15061d2c1cf82730d22236c2ee81a506a614bc3b181910e5208da0aacb3508e62ccc54e8b2f10e615745568a0305fe14640aa8253037a170402688e7051d0a8635c8b2881bf037c39f429d9d76180407a8ebb16621d2c2b6866b09010a5e4ba83cc8413082459442379652162c5938cdf02e2))) (q (ReplayFast.packedGroup 6 0x337473e81a705762c9c361852501ee3d2c50880c313de3bec7af8b0114062a945398afd0c9225ac27b85a1147e03fc0f481d316522a1423b80db1992039425a81c7029a189a072c0e51b3e22bc0d5871d082225a43d6892f04ca085c33d8653073e1a44260841b087e1d2c08940e5835a12fa070c223056209142988b2b11ee1e9205ac6c703f20654593855d052a22c424d86ed0d7e2cac0c58253009a02d43348b2881472c9c01a8b2500f2001a028c1f916622c9c2ae8b2f006a233c051805104e21f6c59240a3966222444e58b270aba233c59789ef0a1e06540fc86c7000e28443ed890310520984197883b0446152429f893f01462cac5938b2f030a172c17189150af2280c28440a38a922cac59389ef0dfa028c09b841709e50116585804503f21d842ae80e10332066c24c81ee81c300e45978045052a07e459387610aba20a414082230186126407081971652236408440e183f207ba022cb27008a2caa036c76100da0e945958b2710ba2cbc2e7876d165100e6016803881af2bb449982b90e9901b63b08a7b150201b43b08b0b03f215743ed80c30932234205ecb0b0f9901b65978b2711b2001c3e485c5164a1574070806d017a14ac2ae89aa817b2cac58f877303cd01b6295855d00da229c59389ef163e1e92036c9ab1655011659788c1116d00ae1ed802b008a01b204ec5ef071a1c4201acb0b006a03142af809d0e420c2411180bd164e11645978aab11b227bc4e186ce804f1d14013802e81a3286c2398aad12dd033e1118859061101ee12d856716550156366858f03121bd42ec403596521c7c3b080cf16622c7c2af80bd164a001c0678b3101aa2ccc01a8b29075e01ec0fc82d302a6036454c86f6806b157c05e8b27164a1d840678b310c8a2ca401680e50072034400381f905a6110429583af063e2ccc00186a702c6170c1e085911242188410e809904462cac1d885651416126401a873114fa1dac2bf40358a460aa414381990fce1fec17582f1006a008c02a40d5964e1a9430d8734819f2ca406780d5164a191c0038b0b02ca24f45998ac701d607e43b080bd164e157c0c889210742035c111886510a60aa442381e9050e1f9c1758555120a17c206bc0cf01ae1d8406a8b250c8e001c585802d01ca00e40fc80bd164e157c49083a104460aa4143819909e106460c880bd164e2c9400386a50c361cd2067c007164a02f459380cf0d4a186c39a40cf965227045998007116603940fc8b25017a2c9c2af8191037a1ce438c8391019d06f63648ad4832305945998a990f9505962af876102ca11cc392416581ca2ca438f80bd164e2704592881716661d8400380eb02ca2a9c45981f90abe064406b80d5093211440de80ad039106f60e080b107822b7437d83cf030906465998b29153203ac072871f017a2c9c003816503f22c942af81e3037a0b4c06889c3032106f605e8b271666039407581650abe2c940fc8b2915321c7c0f18aa703922ccc003815315da2fd459583b90379078e1838b28838307e42af84511666001c3b08b2502a606242a483a9078e1ba20b2c1e3165103ae5018b3281cb157c0fc80e501aa0054009800d0ec206540038b25017a2c9c30489ed1616244413f8b2b1652088c312859901d62a1413b40eb8ec2157c00380e501aa004c00683c5063e2cc4295844104fa0fa43fd40e58772001c11580bd164e1d842af81f9160a0c7c4e080e516662ca450180eb0abe07e4582876108a211f423f87a681d708c42af81f90ec20654592860904562ccc00380bd164e2c2c54c89e304da035c24c898f06e60e84154816481cb2cbc072847308fa11fc3308b2901d614ac2208b1307f210f2075c761032a2c942af81f90c1202f459383590742001c49989cf150a09b40e080eb1655039659280071666280c59788a71266273c4f684510a2a263c55282310a9203944c086cd0dea29520b2c7f102ca0a1a136c00712662c944e78b3306b2102c1d08b2b0a0605aa115cb050ec207e418f855f16620ebc29584411626220406b843d07f2001a070c761032a07e43048b2481a327b400340bd877202f44e08b33000e09b445981f90ec22c94068855f16161c24594829705360a7c44b8bc104460acc59586ff04561e1c07085bb05420a92115c29b052e02f43b08b3316522c9414f8bc10ad2001c1368933051e08c44e781f904550a8624786dd0fd10a7e14d8297017a1d84003826d12660a3c1188b25139e07e4599834b0b6208ae366822a85371c7c594429796522a64599422b84562b1c4c0428f87461d82136c76107462cc2135c223104e0c2205ec3570abe2ccc1dc845b140602f42298b2f11ca2aac1804005800a128a12ecb2b0a822012126c4bb041509264c0816b09da0ea43f04247815a122a11bcb2909aa148a118c0ad039108ae598855b130205ac276898f113e13bc43440e996661b340038b2514a603a43ae421b892a2b1210ac0b913b5083e197865f0511082e0cc800f002615742fa41db83b600b2094c0bb025108160d48d650b160a5a02ec05d0589013e052804e826722ec09942019b3e22bc0d5862d082235945948d510b1625d434c41fb8d761af43f788bf14ca11da0f2c22310aa0a220edc02916162cb20e8c00715da229c5988b250ca2251c3db86230b2e0f644a141c99662001c4998b25139e) (q (ReplayFast.packedGroup 6 0x7d459a855d0a5611fc1d38516814f0304012409796161f6a040c295051601b43b4407f835e1c6c1404067822e08f413540279b3e009a031c0b316622ca4249899115321bda000c001160a2cd2000ca7b16162cb40fc8011002a12645988b25139e08c44998b29002e000408b829105f613c450881e900c6226c21786070b1e25ec39885a715ee2bec57f808114ea019a037cb31164a273c4998b290f0e148c0e2883f0dba279c4e481b5072a061424786070206124c0d182be80cf0ef45028b31158e004400a8499164a273c17381e90be2241421740578a460aa411b8119050d014e47486fb11a9012627c89b6808b003400a81f680770cbc32f8280806f01b410784d10f4500c614a80250062240447e81f91406228c01d8045164e01b45828b0116162bf414280c3006e06540288a73093220a459588d10d86088c3248b3109da02d42c984f70c3e2ca43aa86dd0f8100de0fc8025006223f401d88ff008a2c9c0368b0b114624045948b2714062c844ae822f1052088c1588036808b07e405d8b0b0fb500ee0188a03004a23fc01d8435165100ee01888a703f2011437f8b2b160a0e945988aa300750116018802511fe24040fc80450332066c0d784bd05221dd458287f704d608f45954045852a01140518a8b10f5011659388c10cda209c3ba403180620fb4594403794462caa018c053165601240228031000e0a540fc8025161619b44148281164e088c061832f107627bc24c817d062e015c26e84bf14f62a0458080370c9228fc4b084c6806f00dc3248a3e80af1bfc2e78aab069a2ca2029c049008a00c401dc1f9000e00ec0078011161622c201dc4991422129c0288053065e00ea029c1f9000e0a54585828080930114018800703f200940cc819b035e06543f38b2909e212640f48a110092014c02b81ef164e2b0c2e785f1155a24b452b8a5915fe0c84168883b0406033c234405383f206640cd829109322cac0298b050775014e59c8aad15ed01260cd8499033207e458f888b0092195a022cb31163e07e40228b2b0e8225da024cb391655011658283a4806300940188b2b009200c459581f9052a1d840228b0516162a8c1404049964a1d840248b2b0a8607e401a82710c9a28a4593832f0332066c3f384610566025c2ea808b09e20ba42b840498e0e2cc2022c03116560a540fc8761017a02ec061832f0932222c5988a1100772c9c0fc8b05151629cc54081ef03322ca40518acb04ae0dca018c761007600c458f85b6806300c4598403b806a2c9401d80a7015201bc5988b1f0b6d00ee5768b2503f200ec197882d0c8a193c59386d516521d1c2fd8aad12ee1bfc23988390f2a08c4366403b964a00d43268b31163e16da01bcb0b11622c1423c4031852a07e457682b9006207e44f48069032a2c9c312892701ae01b4355863f059900c655686ff144a280c0f28a550d9a171c3b68b28804b00d459787610aba01140128b25000e00e44f488a703f20654304803115da00ec50d847d08fe126425c818b165219a441880370c9a27145848b310d3e0dac29583a707de074428f83de80772cbc46c8b2f0aba00e40ca8035000e2c940fc86090c9a2cc458288d0806f27a443388d5007620bc3118b3100fe263420a82c680632c1402287610aba00945958b29007207e400380bd032a2c943048b2f114e15441e483a504261c0459882310d86273c363802100922a9428340258ec201140348b29004a1c6c0188b3103f202ec2ae8b2f155a1b1c01b811d0ea21bfc3b686690b9a198c0738469113a141c5088a03151100de3b08045004a0a540fc80bb0aba2cac1e4844309c2014c0cd847d161207ba012c031165200a46cf8761008a01a414a81f90176157459782810612064c0cc819b035e1f9c1118b2b1b6612643b38b0505920094597855d017607e4034819316560c241118295050206bc0cd819916622a7444889cb052228441c58aad15ee060407d80e3040611a2012ce690f1e37843da8d5103760c3c20889690b463aec59881f90aba39f459780351df63d7c2db8483155a17ec2ca8ed10902337c14882f315ee2a0c05c82051e9622741cf829d14561a441398931004a0222018c761008a00a414a81f901761574295807d0ab2039407080db005207e414a853300fa14ac59480450ec22cbc2278031006e126407584e109120ecc17582e700ce0f82075c0690e3607e405d855d165604743dc883906bd0396140819903361f9c13d8499089e0b2417586c5153e0f8403384a281c31d8402282830062036e014807d008a02ec14a85590a56113c07c811f05460bb449540d78446215c41440b5964e27bc55b812f065e0a02051c22310b220a2036c32f0cbe1f6a028cb0b120501165828b2f006a2c9c4f787610aba01b4598804503f2014450d847308fa11fc24c80b5164a001c118864504e2229c07080a3166224cc4e78b270c8a27bc25285030caa05aa051cb2b017a2ca415483a10d9a2a940b985071462084c38083fd03d9014602281f90ec206540368b31165e2c9c4f7855d1616028c3ed89031052030c1978b2b044628440288a030f1e2c045398afd02d219244ec4051965e1d840368b31008a2c2c02881db1d76120c6f0855d032a07e40798e69014600d43ed832f12062cac414822301b62c9c4f786250a8a18fc06b40db9da2) (ReplayFast.packedGroup 6 0xe5409b8103164e279406d85a9101a04ec4da89bd0a66124a081cb0b165a0a5423080b3084612dc19240e383a225da05ace690bad017603581990336049a02dcebb1b3e1ed420889691da22cac6d985951cfe11bc2bd805a80b32cb414a803f03860644299805903ca14ec05a847d02ba038c081823900b9047e6a88d651b3e020c4ba8601023e041a0adc031155a001c5968295014e1d8408b8b33032602cc2118b2b08fa0ef40d786ff03a2061a091cde1007e367c3da841112d209040e6867702c616545938cdf0229047618781bb1aa104060fc8b0b165902a63b08117000e040459880a516162cb414a81f901520a62080c761014e0c5c00381a709ba045c5998b0b165a231414a81f9032a047418c8b27132601b4022882901e62a6424c871f154e280c59581cb02d62844292894904462c9c37f812304ae173c3c0810106e5029e0038b33014e053c5858b2c814f2ccc00380a7164e02dc0128b0b1659029e5958b2902b62cbc08b8007166616545858b2d014e1f6a0adc1f916162cb2018c00700622c9c29f81170ec211cc0ad83bd161602ca018c53f022e001c5998b0b02fe2fe459681b503220a54598876108e606945398a8b02de040c4b1816b14220efc11180310a5200943f3830309ae0c5c4588b290cba29340b084c104ce29ac5958a0315aa1cf41b9804d033a02ba0acc4ed0fa61672099c1c31b65049e1488174822b00fc6cf8b2d1bc201a40414107820e16e459840199aa20884594856b003215dc48d858b0c0500666cf8018808736cc6cf80950085036606c86e300a9035e18a8b331e96120c359867d02290286595862513be2164595835d0142049a041c1c91651010e66e8b27126204cc13140279da2009c07a8ed90f7a010c3f5841d02b1009e6cf83cd004d01860888ae280bf0054008801709e211f418e8017002200540d3805f00c2078426e808303f22c2c596408396162cb448582950aba01a40ba819503b62cac2888b2701e620a429280d70c4a00ec1a3834906720d14041835107a611541c141e1966600540128b0b165901662958058837318041e8418f8de216fa086c875083e28ac274810c82ff07e44874009857a155c29c800882f33af459883e507a1058e5958db50851054e6a8858080333544110856b0031053e03580248227276c4b6889881a32ca46a881bb061e162c6b2856b0da60782057cb2f062e044a046cb2b03e2058c1de80ad16160232056c0070ec205e40f88b0b09ba0c5c59689930e86242c1978b2500f218dc59386df05860962046cb2d0fb60ac4060818e80c72ca40f58b2d16661b1c49989e90ec22c940a988a700c62ab40468039015e0cbc4f38a090dba1bec38c82d90efe02b40cd86e5104a2cac3ba88f50e6d02b6031808d16661b1c59280af13ce1c6455686fb0efe00e44e789330ec2054c45380ad11ea1a3c3bd817f029e0344547816481a308c40dc8b30815f2c9401a89e90c6d02b659289cf126627a43b08153114e2ccc2f78737015a2cac2a18164811b07ac59681f9164a00d44f4876102a60654304863680c72ccc0f58b2d03f21d840a980d1011a2ccc3c180af164a273c363893303ee279c38c85a700c507de592803513d218da046c6f5155a2ccc52e88a7162e02320f5c035164a273c15341538aba291c596412994060922071c29502510076011801c8003000459940a58022005c07140a1814a0284108411d8aae139422f4045802601145964029852a00a42ac40739dce01ca055c0ab023900ae0158b2480af22f402b4143852a2b02081c1031659037e0a98b328167037c596402d805a050a056c0ad016502f60f580bc81fb02c4123405183d60142062c0c501f907d6504842683df2edc3d041ed960a139a0f4cb05040d05d60fc817481532c1405441e7960a0942095c02d0255079658288d083c72c14318417983e22c140bc41db83f22c1443f402f805e1ca204fc09f16650756596806b0061074647f89010ee907361208aa8839335441024029805200b2055c0ab0059071e2418b3281132c14044408f960a023a08acb050229037658280dc82372c1408d41c5960a1a4a0e1cb05074907065828512837b2c1446541b5960a11e20d6cb0515e5069658283ba83472c141db416f960a05ba0cbcb0507950646582836a830f2c144d84181960a1e3a0becb050cad05d658286e882e72c14440416b960a1b0a0b2cb050d81058e582870e82b72c140e6414d960a0a4a09ecb050a3904c658281ee825f2c1428b411f8e8a024c07a84a9116e39fa08ecb2f0af639fc7348b2b0866246c07a87451b3e12a431589a90aea27fa015cb3100fa00aa08ccb29158a200c0a58a9d0b5a15a4166411384f22082035c0c100d504264f680ff02ea17045998a5d14ae29644dd8131021101ce0ea8ebb0e8a3b643f582190c76190433f8f750a5e104c039839908ce3d344018e68807f02ac016400380061e1c0c381c501fe00fa084cb2713da0dc2081c2891052066424d40f996622644293404b965a0a5402540f7865e197c32280f1165903ae594858b1aa206ec1878d65040a0f3466f8b150ad5009e07a8026806b00d40e140439b3e010a073cb2710ba0692072c4ed0a561a6c09e880281c72cc413d83d681c32c1459a40db96561bfc42e86190bed00ae0158322816b22ac23f815a8153)))) (q (q (ReplayFast.packedGroup 6 0x2cbc2868761062e001c01a89ed166600fc6cf896d019a354412a8163079a15ac6b2854b140618dc0e98b3103da1dc202bcb0b16590126286803f19ba01245928cc70d5a10fa02acb0b165901260248b0b165901263b0855d0186012466e876101861264585850d00aa33743b080c30932157400381f90a1a00d44f68b33007e367c5018b2901062a64046805f13ba2c0442e849b139a05a4508810880ab1d842ae8295000e00d44f68b33007e367c5948083132602345538a0301fa27743b886ff1602217448e89cd138e09d2024c05d1661003e5858b2d16662ca454e80550092003c39c819b100d003e5968011001e07e408b88b0809301545998b0b165a2ca454e81f9000e00d4592876113a616d42ae819b0092075c02b86dd067a135427d405780922c2c596805b000d012602a8b0b165a1d840cd855d164a286c0248b0b006a2ccc0038b2d00aa003c59282d7001a0094186818b13ce20c4200805680932ca42da8b33153a2c2c59681f9000e1b74216833d00920cbc1ac40578ec2066c59289d30c6627742588b2707260cdc1bd8343103d01565858b2d00aa1d84033807100ae065401c831700e601543b08b0b165a015c0cc81af00e2019c2ae8b2516662ca454e81f9000e00fc36e85ab0412021406382310a5605940be854908fa126403a822900f6035459681990aba07e40ff80d30132073c2cd408583b20622039c4bd006a2c940038b3305ae279c5858b2d0ec2065401c8199035e157459485b513a62a740fc81d702fa2cc4118889100021f9c0c68ac508d604640a3814b0d6a23b4276839303121b34026816d07520b7c408405780e2019c5858b2d00aa1d842ae8b29164a16d45998a9d03f2001c02b86dd067a0d64197804880af019c5858b2d00aa1d842ae800716660b5c5948b250b6a274c54e81f913ce01cc2398499031a1cc410d8ac508d6015c59386b509aa0dfc454842515e101ce02a800716162cb402dc7610aba075c5928b3305ae279c0fc81e500b5012659485b5067a076415484d5050e2c9c11189ed009101c602a8b3316522c942da87830dc6132a033cb0b00aa2cb43b0855d143607945858b33000e2cb43b0855d1436075c59282d71412279c0fc805b96622ccc01a8a1110061a6c4bc860714c501565858b2d00aa15743b040558ec22ccc02d8b311122272c003893316162cb40fc805500e21f0c24c8a1080ab016c02a8b0b165a2cc44e580071266233c062405596162cb40fc8b2916662a7414a805b1662224403389cb000e24cc3ed8281061201fc1118055086e08d45938ad500e6200c10180d90599015659586ff16160c241118b2d052a2ca40fc807f0fb6016c598805502d62ccc59889cb000e24cc59484ed01ca03e42c78aa70ef901ce0cc8b3116660a443854067966600fc0ac822880ab001c5958aed0dfe2ccc16b89cb12662ca454e8b0b165a07e401f8a1b08e612640bb818d00aa03fc36e8225030a11ac27680e506e604140764055800e2cac57686ff16662ca454e820900aa01ec042405b96162cb40fc805b0ec201743ed805880bb1d84060849903c9016e5858b2d0aba1d82027cb2713da1a3201bc71b03e607e40f88311165621540fe82a9106e03ba018c4e100220372013cb33007202dc01240079652001c0138031004e088c0808761022e001c585802e80632cac42a8067165900be2a18b2d00ba20a2013c11700621d8401a803f1e96367c0548d650f6a162c59984831ebe001c7688efb16162bf4580871f154e280c6f0811d024610444b48027038610dc5988ebb164e337456a814515060e7c348804f166600c42418f5f022e1d8401a803f02023d2c77d802703863aec768800701522c2c08e8123154e2bf45808b310e3e10dc5938ad5028a2a0c1cf869119ba2cb42198de11b3e1ed42088969052a2fe437f86fb1b6a058c05c89310cea05043a5827301121fac76c802f012639fc73486c703aa00dc2c480fa809f210c3be887b00b62ccc01884831ebe045c3b08035007e3d2c77d802703863aec768800701522c2c08e8123154e2bf45808b310e3e10dc5938ad5028a2a0c1cf869119ba10cc6f08d9f1aca1ed4208896914062a642c580a710861df443d87891cfe013c4d989cb138e273c57c80b515623324570817b0af61d2c1b98db504e629fc46d8d5100e5013e0548035007e001c5858117004e10dc593871f10f639fc0188aa70efa1e240278b3309063d7c3b08f4b1df6070c75d8ed1023a048c57e8b0116622b540a28a83073e1a4466e8de11b3e35943da841112d2162c6a8808312ea11bc3a5827301121fac76c802f09521f8c57081f506ce1fbc07d89e509be2c544ee405b8f1239fc57a814914b20e540fd89e51aa2020c4ba846f0e9609cc04487eb1db200bc25484df162a16a2013c11700621d8405481011616047438f879b154e2c0457e8f4b0b16029c59586ff0ea61cf43be804d071e036c3a08ae106ce009c0ad865a804f354459984831ebe00d477d8ed1000e2c2c0918ebb15060e7c3488b311b662cac6f08a031aca00fc6cf8e7f02062c9c66e89e50172020c4ba805b04e602243f580271db239a40178931008606c4664874907a9036e0548031154e1c7c053876116561bfc3be87890e7a01340d0800716162cb414a8b3314062c0457e8101007e2bd437c80e314b2) (q (ReplayFast.packedGroup 6 0x13b424e813c8013003401c8761002207e42ae816f0012135c239831703c6068c23a83b5093a1f9c58581b704b219b200ac89f037d00465858b2c800300045858b2c8003004459887610386003401c80010ec2005c23f80d3096212f45998a03002a157400c8317000e2cac00980a10ee209fc0e98060802f1d840088b310aba079200ac011166214ac3b0855d038900460068b25000e00d403c40018ec215740038011002e11f40f48000801b1d8459981a7001a2c2c596819303f2157405d8b2b121a0c2415782bd0222043c00e8015004a00843b0831d09ae05bc17e870c8043001c59985b70ec212dc192401d961602cc3b04019800e07cc0f8868a801b00345858de0801b1d8401f801900422ca400687611666280c5858b2d0326157405d8b2b0bf60072010cb310a56113c0108b3100fa029459480370065008659681f90aba0a5405d802901e22434015819904f5007600388a7155a2ccc57686ff0572261a006cd650032003c7348005007e367c3da8cdf0c5a10444b4815708721e4c5978e7f0af603d4378802d000a003c7348e7f01ea2cbc2bd8035007e3bec5948d510b1610844d4825f020e09cc11f802719be2ca46a8800f0b1600fc21089a9001a337c5948d51001e162c01f8421135200147348e7f01ea2cbc2bd825f0ec20c5c664801d08ea008200ec44f00fa162c0b88b331ebe120c5538a030d2200c401a803f0a56001c2ba8761001e2cbc18b857b1cfe39a46cf8efb0fd611840e1801d165636cc37f8aed021a09ba018c9af011d003675d8b0b006a3bec002800f1cd239fc07a8b2f0af6097c1e18cc902e21d8401f8d9f165a064c2ae80bb1b66243403b84ad096e003406b80bf10ea09a402080ae804f3af40138b3100fa029401b8032804f2cb401a8efb000a003c7348e7f01ea2cbc2bd825f078602ec0138f5f135e1a540474021965e24e402385728033337c4b680b7003200845858b2c805b16fc0bc4021807e367c6b287b50c5a10444b48b2f1aa225d436987610aba032c24c80210176009a010c1e50ec21574597800f019601d424c8e69000a055c2bd8e7f01ea1bc421c8793006a3bec5988ebb031e1d140838273047e3d7c59984830d2200d459889cf1d762ca43b0855d03f202ec14a807f001e001c77d8f4b150a0224585812906122b340554019803202ec01387610aba001c59985b716562c2c21b401996162cb2002c00516510036597831700c900160028b0b165900162c58019000a331c01f8b310a561d842ae81f9001a337c5938b331b3e35440108067161603340648205025610fc0b28173004a06540798db319ea33cc29e853704f60c5c26e812d049900862c58019000a331c12a8d51164a2cc43b0855d03f2003466f8b27000e2ccc01f8d9f004200343b08b27005a2c2c23d402d801a162c00c80051aa22cc43b08d65005a070c6d94021965636d406884330566024405e87f10e861cb408981950736009414685230476137454c8cf519e621f4092812d003e151c366848702a2227c2a4880f16221442002cb31001a337c5938761166600fc6cf829500d205c408a80bb006201f4014844f1aca18b45958db30e5a354405c824313b633246e58757083e22f400281428033003466f8b270ec2354400c8db31616378408a812a803300640068b27000e2ccc0108071144a009c2db4021801a2c9c1598d510ec2157466f8035007e367c5978b0b1bc2064c1028195041a00840564019801a337c01f8d9f1aa206a40b18b0b1bc100363b0800d007e367c32f8645165a378459281f90aba01b4075400d8ec200fc0068019009225b40fc855d052a01540288055001a00640248d511652015c5958db300b5014666e8051006a00fc5948007012e35944f6862506ea3374499807f1aa2033c59986371602277466489c7139a087c53f8a0302be1d6a02dc1bb0ec201a41878035007e367c3968d65052a15740fc807f019e001c2818ad503620774089402783f21d842ae8069004e032c05b849902d6149418b8007034a06d404384d7029a0f9c3f3820b0dae048202bc01900921d842ae84a7033606640fc84bd0261015600c804903f200ca018c091006101466a881a91b3e2cac6da843300a21cb410a404996162cb2019cb3100fa0e9c02e4019801a00cc003804916561bfc5768b250c4a36cc3b086ad198e0df401f8de1087e006466e847b1ac901266638761007e367c0f8804912da157412a8b0b1bc21d0c0a983cc80932c2c596403396162cb2009c00700c62cc4295876116662cac34585b70d060e9c0f98473025d003600389ed166600342e780731656217402a8b2502aa1a8c55688a715da1bfc5018986801b1d840038b33001a05fc501822d000e24cc59887611306070c4a9400d965e14343b08317000e00d44f6803f1b3e012400680130066016c59280570c6e15740648b3119ba079c0f4871d0962039c0b14055800e01cc595840f0176015203ac761000e212c4998b31110e14ac0b94073800e01cc207807101760152039c0670ec200fc6cf8163161601cc0f881931216092a039ccc704a901c63b08b33000e16dc23981f100c61a0c0d68b3080cf2c2c6f0405d8ec20174003405b8182016a02ecb31058e14ac1f781bc80b72c2c5964049965e012402d80bb16162cb202dcb2f0092015c6638b250216) (ReplayFast.packedGroup 5 0x2c585800d165a06542ae81f909ba0c5c0038001164e27b4599805f12160c64414806d014601140c18b2b039612640a8854514da263c4838754802301e4592400d8ec22cb40ca855d03f2001c0008b2713da018c2e7882900da0912005c0070ec22cbc031800b165607c4585890a8017000459385cf000e27b43b0840f10920cbc59681f90aba065404040018ec2001c000800b001a018c0348b0b165900360008761000e093c58583fb07ea2cb423d80cd019205d2005c0010ec2001c5998b310a56070c1d38b2b0ac62bb437f81c10b6e093c0e98aa711d100264438032800726bc0474001801a1d8401c8317002207e4460801f0006067c00084b7002e08c401381b703a600245948b33006a2cc457e809f04622a64553800715da2c0403781348013097400e4001803e0034001801b033e00440fc87610aba23045998a03154e2c940038009046e005400f8003033e001c0068b25002207e401a803f0ec215744608b33046e0c9c0048f5f000a003c7348e7f01ea367c6b2800b0f6a331c27184110ce600e42bd867b0002337c10081570de200b45948a991aa221d4011896d14062a9c0e38efb15da089c58580e912fa378411884df135211140838273047e1a447a580890fd604cc137401596560acc00a81c30461005600a8188803f1d840088007001a018c5988b331616007c23981ef0135007e3b0855d03c9005e2ae8199033612f40f44003802207e4460800d1666280c01c8b25000e005c22e801f070a09e40ce80270a56000c2a48aed0115000e06f87d116522ccc01f85230552000a00fc00d164a2ccc5018007002e117400f80110ec2157400e84b1096e00a444f80210312079411840298ec200442ae8035000e12c40eb84b7000a003c7348e7f01ea00fc6cf8d6500161ed40068cc709c6104433980390af619ec0008cdf036625b4369823302ae1bc40168b33140611747af81f91182071c5928efb0ee22cac6da8d51046e154c4d48445020e09cc11f86910052273c01e8197025100a67af80351df63af41e18f4b0111009e01a88c1001a2a9c592800716662cc404f809d01622ca454c858f15fa01bc58789eb0dba279c31b4021802207e43b0855d118200345928b33046d007600687610022001c5998a0300720c5c0db81d30ee22cac00e87610aba07e44608b25166622f411b81ef0332066c098401d803a070c118401d8022001c0068b3314061d8401c8317036e074c3b88b2b056611745538139037d005e00887610aba11cc004819903360602004c00d001208c459880390ec2004459484d708e607e42ae88c1062e2c940038b33046e2a1404e8755036e))) (q (ReplayFast.packedGroup 4 0x2cb403582950ec215740fc8001164e0cbc01d804b0332066c23e8130800b001423984d70606046c0b783f10f8a0e0446c81d4800b1d84596855d03f2000c0178223000e24cc0008b27166600142e784f5155a229c0ea88711316014a002c7611e9600d477d8005000e15d40078e69007e367c0008cdd115e06ac005862d082237844b482650ce61e4c00181c31d7606e41cf8f5f1666120c3488601086600342bd8d6512662c9c4f68e7f01ea1d144ee8107138e27341398089078626a449880111b6a025200ac079164900460038001164e27b459986ff0c4a2bb45808af502be0dd2001cb2d052a00043b0800d062e001c59389ed16662cac37f862510ba005457685f7002e1d845968f4b006a3bec007800d0af600fc6cf800119ba22bc0d582651cd2002c31684110ce637844b48793000a055c14a8b2b002239fc07a818f073e0c5c00a8f5f1666120c348855d03f225b46b28b270c8a00ec66481af00b2010c75d80931352047c3de82730005005e2a2813f0d9a2bd200ac7610aba07e40008b27000e06940da83f1077e077c3f3803b13c100463b0855d03f2000459380071666103c2db803b08e606640cd814c801b002c3b0800716662cbc01c8b0b165a07e42ae8025029e0efc59581a50b6d002e5948001164e001c01a80110ec2) (q (ReplayFast.packedGroup 2 0xc0bf803280172c94027801915da1b340de853f07f2059c1bb8b2d1436078a004c00316620004593864501ee002459240058ec2000c59881c31656000459380071666004c20785b7014a03dc2b94003961600d40008b27000e00543b08b2d0aba07e40068317000e24cc59981a7000600bc15582b5000a) (ReplayFast.packedGroup 1 0xe100022c9c3b080071666000c598852b03860e9c595885d000a2cbc18b86ff001227842a2804d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088008000000000080000000000000000010008020000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088008000000000080000000000000000010008020000020100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088008000000000080000000000000000010008020000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 87, 100, 175, 219, 231, 235, 251] 0x800088008000000000080000000000000000010008020000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
