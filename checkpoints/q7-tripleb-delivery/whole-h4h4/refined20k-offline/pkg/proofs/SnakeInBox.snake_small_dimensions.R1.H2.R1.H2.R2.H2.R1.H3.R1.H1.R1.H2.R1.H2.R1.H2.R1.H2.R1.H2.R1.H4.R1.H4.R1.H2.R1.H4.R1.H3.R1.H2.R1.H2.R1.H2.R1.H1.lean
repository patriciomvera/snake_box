import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13866927e)) (leaf 0x13a26c4681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x150870)) (leaf 0x1762d459833)) (.fork (leaf 0xb614c2581b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14f69728c)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xb215422815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1438d6)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1578fe)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb296)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 45 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1be2844f897)) (.fork (leaf 0xde14427847) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17def42a6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x149862)) (leaf 0x1622a453889)) (.fork (leaf 0xee1642b817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x148e8a512)) (leaf 0x1822844e899)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13ae6e4da)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xba1442680d) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1776e72a2)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x153ea028e)) (leaf 0x3483905a0a814a28842024)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1822f45a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x146685286)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c428831) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1646c1298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b284)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x184f022aa)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x10315d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x15deb4294)) (leaf 0x1d22e454889)) (.fork (leaf 0xee15c23817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe615c29813) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x1101b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 49 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x139e6c280)) (leaf 0x1ba2844e895)) (.fork (leaf 0x19a1b42684b) (leaf 0x114a27))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14785e)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101d1)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145683286)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a21842884f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 38 [37, 54, 102] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x14227c4781f)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15aeae292)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae15c29847) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x149e8c516)) (leaf 0x1c22844e891)) (.fork (leaf 0xe616c2b853) (leaf 0x112a23))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31853) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb29a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a6ed2a4)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1566a5290)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xbe1642b817) (leaf 0x5702e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x11b806))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x147e88288)) (leaf 0x1822844f899)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 43 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d284)) (leaf 0x17e27c4b81f)) (.fork (leaf 0xc21442784d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1101df)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15eeb6294)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104177) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14d69328a)) (leaf 0x15629c51883)) (.fork (leaf 0xba1642a845) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3b472865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14f8ee)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x140850)) (leaf 0x1ba2744d81d)) (.fork (leaf 0xba1342580d) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15069928c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1aa15422815) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x144e82286)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc296)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xc21642b855) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x17e2844f88f)) (.fork (leaf 0xde17c2784b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x154878)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x159eac292)) (leaf 0x1d22a453889)) (.fork (leaf 0xbe15c29817) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14968b514)) (leaf 0x1422744c821)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca29a)) (leaf 0x1822c456891)) (.fork (leaf 0xf21642a819) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b66f4dc)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x148860)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xbe1642b847) (leaf 0x4f01e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d42a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144858)) (leaf 0x1c22844f89d)) (.fork (leaf 0xae15429843) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x185703604)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10915d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e6b5294)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14ce9228a)) (leaf 0x14e29451883)) (.fork (leaf 0xe616c29813) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16ced229c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3d877) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a66d4d8)) (leaf 0x1ba2f45089d)) (.fork (leaf 0xa21342280d) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43584d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x176ee62a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220438861) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152e9e28e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x145e84286)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c868)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1b21642b855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1428d4)) (leaf 0x17e2844f81f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15587a)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10e189) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14a8e4)) (leaf 0x1722c454889)) (.fork (leaf 0x1ae15c29817) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14be9028a)) (leaf 0x1822844e821)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec598ab)) (.fork (leaf 0xd619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e86c)) (leaf 0x1e22c456831)) (.fork (leaf 0xf61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a85d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 44 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1418d2)) (leaf 0x14227c4d897)) (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21b43282d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x153876)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1576a7290)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xee1642b847) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda19422825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x148689510)) (leaf 0x1822844f891)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 40 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1141df)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14b866)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b4758ab)) (.fork (leaf 0x110197) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14685c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x16fed829e)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec35863) (leaf 0x122894))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1386694d0)) (leaf 0x1ba2f44e89b)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac6786f))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f861) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14fe9828c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144681286)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe214427849) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1616bb574)) (leaf 0x1622b45588d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e434839) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 7 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 45 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x14227c4b81f)) (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e6f52a6)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1498e2)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f195) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14968b288)) (leaf 0x1c22844e899)) (.fork (leaf 0xe615429843) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1686c9590)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13b66f280)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x19a1742884d) (leaf 0x1ee3d4798d3))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1546a128e)) (leaf 0x10e1a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x87))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x146685508)) (leaf 0x1822844f89d)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b4f4)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1857032aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x10815d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15deb4566)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea35462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1141bf)) (.fork (leaf 0xde1a433827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c691520)) (leaf 0x1101a1)) (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16c6d129c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 41 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a66d280)) (leaf 0x1422744681d)) (.fork (leaf 0x19a1342580d) (leaf 0x2023c4778ed))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d234464889)) (.fork (leaf 0xe21b435865) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c841) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1478de)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145683504)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1626bd578)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb215c2a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x142854)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3103205409812022443084) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15b6af292)) (leaf 0x1d22a452889)) (.fork (leaf 0xee15c29817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14585a)) (leaf 0x14227448821)) (.fork (leaf 0xb615c29813) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31833) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ca38c62865)) (.fork (leaf 0x11318f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1696cb594)) (leaf 0x1622b448831)) (.fork (leaf 0x1b61742d853) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 48 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x156ea6290)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x148689288)) (leaf 0x1c22844f899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32462845)) (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 47 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14267d4f8)) (leaf 0x1be27c4b81f)) (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1887092ac)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15eeb656a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239c54869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14d693524)) (leaf 0x1662ac51883)) (.fork (leaf 0xea1742c855) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16f6d729e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1408d0)) (leaf 0x17a2844e895)) (.fork (leaf 0x19a1742684b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e871) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150e9a28c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xea1cc32835) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x144e82502)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18ff1862e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x161ebc576)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xb215c2a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe13c2580f) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a6ad292)) (leaf 0x1622a452889)) (.fork (leaf 0xee15c29847) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x149e8c288)) (leaf 0x1822844e891)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722d454839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x168eca592)) (leaf 0x1822c456831)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 43 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13be70280)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1488e0)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5602c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635469853)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1448d8)) (leaf 0x14227c4e821)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x141e7c4f6)) (leaf 0x1be2fc4f897)) (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15687c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15e6b5568)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b817) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14ce92522)) (leaf 0x1c629451883)) (.fork (leaf 0xaa14c22815) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14f86e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b617c2d853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 44 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13ae6e280)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0x19a14426845) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15369f28e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x145e84506)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x14c8e8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21642b849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x140e7a284)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1558fa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15d6b3294)) (leaf 0x1d22c454889)) (.fork (leaf 0xbe15c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14be9051e)) (leaf 0x1c22844e821)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1b61742d84b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x14227c4b88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b42682d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1538f6)) (leaf 0x1722d44a835)) (.fork (leaf 0xc21742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x157ea8290)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae1642b847) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148e8a288)) (leaf 0x1c22844f891)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 47 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1be27c4781f)) (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2444688b) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x160eba296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a859) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x18e31461883)) (.fork (leaf 0xee19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x111197) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1468dc)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439865) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea39462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1706d929e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf616c2984b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32721c3c1cf0d890e161b3833286fb262c45d837c87072734515437f96061f94408437d8e9e2f9c46a437b87c20f6c0d543798b4616ac03f85d503790dde64c81b30c6e087a186c3eb06190dae6208c2486cb326c0d382d486bb0cfc133832e86b7071444188b710f90d6612d833286ab0ccc683832c86a7132c26381bc86a308bc64c434d98762fcc63d434b986a313c615434996be2d840d84345920635740d88b5f18590cee5358a65037d0c562b28676861b0f940d5430582b2056c0de430388e211bc0d5430194ba32720c3cc9f1576061c55f42ff88ca118c0d542fd886e10f40de42fba28e455a111c2231f410bc61118f9e85d7088c7ce42e984463e6a0a0c1411d6d0b9e0a08eb485c7050475942c982823ac2163c1411d5d07ce0f98ea8858b07cc75342c383e63a9215fc1f31d450af60f98ea083fb07f474542bb83fa3a2215cc1fd1d0d0ade0fe8e84856b07f474142b3801639ea14bc2171c490a4e10b8e22851f085c710428d842e387a145c2071c0508361068df2850708346f8420f841e379210cc20f1bc507de6ea821903ee371a140c2191b8509e664789e084eb323c3d0426d99261d8a12ccc910781095e64a80c504ab15340a5425388d606aa128cc9d0c6a092e1de84288453053c64a42279f663ed4112c9f7077e3272111cf9500023e5a110c94b129a253c4a881bf14fa2a04655421f845632620dbcc91036a06da015cc95029600ac0a8421d97fa32640348c9c84232d945b381b08417236c69e88d8841337ec6fe80ab8f3e02ac64f41fd9cfe071474041f39d3a3a7c0dacc99036a227464d41e59d1a33b474741df9d723aec0eec1ef1931050675581c91d59044e7358e6919ca38fa005c00b1cca3952005c21d0226085c71382131c320844704820d1bf205040ef81e503e607f40ee800b22aa454c6c4400b8016365a0eec1dd1b4907f61048dae83e707f46de41e583e637320efc1df1bb905061058dea8227085c1098207041a083c71d8e3d1c5238ac7128e151c2e382c7028df31bca05040fb81e51b8a371c6e08db5022636ca0a0cdd51b9e050464a421d842e084c1038e4f1ca238fc10d8e371c4a385c7018dfb199a37f210dce3f1c5233747154219843236c40e08db2843307946da42179c36071c70e4213840e084470342078426085c10381f703ca375c6ec8dd11b8a371c6e08db5022236ca10bc20f1bcd084e1068df484230844107820b1bd108461068df6841f377c0018de0841b37b40e18dee8417077c1038dda83bf07cc0ef8dca83e707f40f98dba83fb08240fe8dac84130824105915322a2361a105c00b1b2908260ee8da2840f077c0fb8dc883bf07cc0ef8db883e707f40f98daa83fb07f41039151229e3612103c00b1b2507f60ee8da083ef077c0f28db683bf07cc0ef8da883e707cc0fb914f229a360a0fbc00b1b2107ce0ee8d9e83cb077c6d381e503e6452c8a48d7e83e7002c6c641e583ba366a0efc1df03ca45348a58d8083cb002c6c741df9b3a07766488d98801732346c54009801234ec00541d7801234e400541cf801234dc00541cd801234d400541cb801234ac00540078012343c0054005800a32ec00341c9800a32e400341c7800a32dc0034003800a32d40034001800232cc00141c5800232c400141c3800232bc00141c1800232b400141bf9926323c65341bd9922323465241b1991e324c65141ab991a324465041a598fe002a0c8cb410015062e5038006830f281400341859406001a0c1ca01000d06064e1800282ff2704001417d937e000a0bdc9b9001505d6458800682e722bc00341499156001a0a3c8a7000d0516451800682872284003413f913e001a09ec87b000504e63e78006826f1f1c00341338f12000a098c77d000d04b63bd800682531de400341278eee001a090c775000d04763b9800682371dbc00341178e72000a08ac7370005044e398800282231cbc001410f800e1ca400240fd800e1c9c00240f9800e1c9400240f1800e1c8c00240ef800e1c8400240e5800e1c7c00240e380061c6c00040e180061c6400040df80061c5c00040dd80061c5400040db80061c4c00040d980061c4400040d78de2002206ac6ef0011034e376800881a31bac00440cf8dd20022066c6bf0011032e2af80088193156c00440b78ab2002205ac3d7000902c61ea8004815f0f4c00240ad879e0012051c3cd0009027e1e58004812f0f240024093878e0012048c3c50009023e1c68000811b0e2c000408b87120002044c3850001021e0e78004810b073400240818396001203fc1c9000901f60e3800480f7071400240798386001203bc1c1000901d60df800480e706f40024071830a0002037c183000101b60bf800080b705f4000405982f6000202ac0e50009014e071800480a30384002404f81be0012026c0dd0009012606d8004808f0364002404181ae001201fc0d5000900f606980048077021400040398102001201ac07f000900ce03e8004806301dc002402f80ea0012016c073000900ae0388004805300d40004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12262448c9e8bdf00044e241cf839e31ca2f6c1d70de50e4600083908bcb031c64987ba8bc72afc64f45e180061dfa2efca61193915860e28188890f121c64f448b8916327a246c48d193d12462488c9e8397072c2b0448f891e327a2eec1c9116502560e180948bb7070401b4231846232621ecc00507b107460e481d0845b08b464c40838006020a1c0c1c510f90b3e1678c9a85a30b4464d42cd859a326a003c00707010b4e1698c9a885710ac64e443383ae31ea214c43319390ae62148c9c829b053464a414b82963252147c1c30f15002600486fa841f0ae41478e73022639d464a8e551cb2390c1078e29021238aa147c28f1ca9174e12d83630669174657f87e515d5172e1f783f50355172662e890b09cd171e08281010355170e64c81e9035a087a2e0cc99034e08e411a45b3992a0dc4031814a8b6315bc0d545af80121b6c37d415182a23252216cc9d085210b41d68035037915562aa8dd2851f0a3c72e43d387a6446a2cfc3d3223108261048dfe8a27144c707459d97ea2f422cdcc9b018a0dc416542af855633bc1574599a1ee2ffc87c4595833616522cbc19b0b42165604382ac8b27401421f90068b233cfc4a98f408b1f0acc2a9814c8b170fc457545899ef60acc7bc45879e9a3d3c79f8f411e66342c7954585a00a29b4803457f927a326a02dc05b00b2087a035c06b192915f608386e3066908ce1198c988af730ec61a8caa8ae30e9434b85a28acb0e942afc6850b45157635882ca8ab7078c19e83308ab318f40ec8608885f1d1c515436f916e22f40d842b386de3252149c27d04f606aa145c1e30655086e2178c9c842f22fc46081b0842715ac30985a2840f070439d41fd97be28ca0f9cc9b113225344a041e5952a2a440d84155992a08a46698154828313242628ca8827740142279006801707942ac814103e6083474d81fd05260a2c00582070426085c73d8e7d043604ec7158e6b0ff637f209dce031c2e0acc7148e691c1604ec64a42b39c4a384c7118e391c963954730428b851638cc15981131c8d0a4e15981130526392c731800b1cf915660ef8ec483cb3b6476b85591d8e07922acc20d1d2e0b1417382bb83be3b0a106c2bb0ab20a3c731820d052639322acce79051e397472a428f841a3924723821b041f07dc717420d83ee0a2c71a41f7851e15642ad820d041e15540fb455b841238022acc5131c21155664a8dcf00d637422a7cf87000e3e222a4cfc1000a3f0a29ecc952116154c844453ba1da2fa48774539a26e075c89c4297a27e00248a04293851638e414b851304263852145c2930a72082414545398a26384a29bc0a715fe327a165c2cb193514b62b183788a57326411e805d06a1149e1e3851d8716308a289ce0b018e3832288ce691cd621ac43281be8a1b028404a422f96061d14515422b985630b455383c680eb32641158075045d141e3a78501960628aa27fc56d073a16b227ecb030e9e28aa27dcc3f11f230aa27cc3b307de0e4227bca9309b113d664d84a509e302f40de44e7984635bc615425388ce094a16ac2d51935139662d8b571845138e25b80970979138664a8bfd043a095464e44df969e2d440d844dd80ca10a226dc25d04be06aa26ccc3d168e30b226bcccf0559135616d8197055d134e12f809480d701ac64c44d18c2a15b42d144cf8baa175c0de40f381e603dc0d544c394f62a140df44b3993e277457d8a93187a12b2257c32b066a34344be44ad9576327a255c6850ad619da254c2db05a5129616582d100ee128e16e81bc893f43345d790ce89372d745e4449983320e5224ac36703aa0d52249cb19164e32aa1e8c6ab07a11216436886f1955109664c8c9d084218f41eb84290456024c200c07503790e2e554838a82ff2a9c5754031a23a1ad488f402782fe2baa012c027004a00c4200842502a5120e3ef8aa915d50f4e88a911707a6310c64f446d8c6a11b2240c9d108ff1a5c244447d99e208c21e7cbfd079d10060138025006210042258c9888f72d6c5ac81b088ef0cec5164475885a3272239cef51e150b8679f82e11e8111b61de843488c3226c230415382a632520bfc17f145511963c6838e88472c0c2114463993208d4679835088c331741a4844d973a35a45d0444b992a0d9c0aa41cda202073488144479a0a0caa1ddc3610775110e82a84cd20ad053e64a8cd1029d031e0638c94888340a481e4431a12a072c84b441fa242107a213cc9506ce053a202c405027e2e7a212c027004a00c42008c99192a0d9c0a744238fca2bb2210cc9d0c7a10b20a1c1432255107e0a1912887d30fa464f441d98ae313c655441b865a340c19444159316105220ccc5d11322e6220ac8bb028f235c0a388d4881f2e6c6be8b9e881722ec5e8440582e60524469440199a632520dcc64b03710ffe64c835107ae19245f383be87d3123468a848e87c706fc19d89c7145d0f5e64c863d06a10f5686685d9219d0f4e88a8699222d0f461308676828744940e79126827f04fc0a188d2879f2f9c1df43cd922a244c0d843cb8692308a1e4ca6917d628b21e3c90f121a06c21e2cb57173231740628c9a87831f7c40843bf96ae2f4a1ddc273065108d611a8c98876f267c1ac43958b4e34542d4439393160dfa1c7caa9121e1f7c3c5438d9936242c62e893c87172a9c0d843898862)) (q (ReplayFast.packedGroup 6 0x1c268508b5d21450bee746819f1d1d0826104875305f51c1e3838709193d1d8e83f8b1520f9083e107820c8ec331745ab8c2a8ebf307c60e8b988ebb07b40f78bca8e471c8c36981bc8eb731745ab8c2e8eaf0ec4263861c8307060c5d0475580c632523a8c5190a1d0d6e0d8847b11360d6a091c12b024612223a4cb4d185d1d1e6a288128e83327c4ef873b8f3a12b239cc0ab0f3a0fa239bc6370c111cd60f6873386ce106a398c39d0e5d0616516818514551cbe1da83908307060c5cc46798d3a19e433b472d86ce3252395cb47184d111622281bc8e53182c65446fd86c21bf2393d0d721b20f5485e90c08c433bbc1278ef08433188434885ec83ef40d4824905e822707dc08982188e4b3bbc4718ef08e47327c05284cb07d11c8677782411de11c7e44488e311b51c7664a80c502951c6e78a8f1c8e331a1c33b471786ce0cb238acb650e1d1c4e79f89611e811c465f38bca8e1f27342f7470d87e60fb40d5470b84de09c40d5417584c609940d54145828a05d420747099f460e9c7d247079f46277c7d2470392961c0a382cc9506ce052a381c95119551c0682690628dff0d9c37ec1ed06511bee5ed8be519551be61b78bca8def253c0df46f586d232a2379c33b037e27640fe412d8e9628b4093812d1a8a205a378c32919ee0cba098c74d145a04c446b46ef8c2a1562376c74f17e228aa375cb0d0e9e1ba63ce899710211b9e64d86b10366166a093c12d024e204a36ec9850dab1b144be42cf859e33c416846998d0a1a62369cc9f0746131c24846d18e8a081a364cc9b05b6069c16944818902327a363c36106691b1645c88b503611b0e3a3820681eb15a42b381aa813b11ac07a809c8d83326c16e80bd059d1afe4e785ee8d7b261445d897c8d4b2d2435246bb8d561ad46114243848609241a946b997562eb40df42d399360b4c66b82d488fb326423e83508d331a6461246b791761aa65f08bd48d4b274c26b45b18ada16c2349cc9f0d0619f405283e887330e641c8468f873a0e42341c239047a0d4a33fc1ad0ac119f611c823d037919ce05484888cd7041c2a2850e8cd315d4269c6850ced0276061809d09a5199e61e8b4d184919961fb83f903550d360548c9e83af2c040eb89990699198e85790c28cbf42bc85f42e3a14a4204171465da0b641b232dd031208919668059020857f3f7c7fa428385060afa32acf451eb10b1e1638f2e8ca73c6479746519e323cd215ec2bd1e15077e0ef8ee68aab3b3477345539d9a3b822a7c5490aaa3d1a2a4c2c70aa63cc2163c2c70a9e3c6a163c2bd0a923c3215ec2b5058e3bda15ac1df057a3b8a0efc2b503be3b3a01bc00f001a0704032837b006d18a627c8b3688c3037c06d846088cb070c3d384648aaf30243b5453b98ee2ce229ccc7710e514d663b87bc87a731dc3b443c38aae14d2162c6bb078505e6373817883ef07dc162421983ee396410c853b1ce10ad60fb82b50a72396a0e6c1cd07a514f629e86288c9f432486e464da196436a325d0ab21710bae83c82ea8c8b414c8334641a0a2419a31fd001202d18e680190168c67400c80c4227844e3faa111cf65044518c679e8f508c5f3cf47a9400b80163c0a173c00b1e010b1672c82b483ef0b140fb8e30858b38b47224297a25e0a5a15dd12f226508361068eea85030834774400b841a002c776420f85023b42106c62f05760b9c162820f041a3a62317c2811da918ae1408ed2852f44c414b4143a246050a1e9d11307a518a688883d28b3f443c2cf4589a21a167a0e6d0eb039914f687481cc8a27439428942f1a1c20bc2175d08705d50ba684282e88863420c218853d211d10c6218909a844f3ec411342c99f5e0b22161cfad05850afe7d482be84473ddc11142b79eea0ada146cf7305190a0e7b782828aab3cb42a9cf170a9f3c242a4cef3058f3b7c15ec1df1d950ad6737821883bf14ec0ef82c7057a3a4473682b483bf077c75e453b9cae14e67168e408413370410442fb9b7e082214bc2fb052e14e489e4297852e451217dc2fb0a7614e489d453b852e450a0e6c1cd21fe14ec87a41cd839a4422289c51321fa14ec8794513839a441a178c2f121f614ec87842f1839a4412175c2eb0a7a424a175c431213d0ba6174853d21210ba6218909c85c70b8c29e908c85c710c484c422785c60ba41138fbe85d315247e642e39f9e3f62164c2c905c6089c7de42e38a923f2a164cfcf1fad0b0e16182c9044e3eea164c5491f910b0e7e78fd4857f0afc16182271f710b0e2a48fc6857f3f3c7e9422384460afc2c48f84857f153c7c942b785e20adc2c48f82856f153c7c8428d85d60a342c48f80851b153c7c7428385d20a0c2c48f7e8507153c7c6428185020b8c1078e9505850a060ef8ec08433086416482bf056e3a4a10cc1df1d7d0826146851304120a0c10c82810aa913e62a98c94894b129464d4189838a07a40d6818889af00044f889c489ab000427c419785b6065c26b84d489a7070c26944998bae1262254cc9b034e12a2313c1c503ce06bc0c443b793160eda1c7c1c3071d188e19f83588c3f12f468d84be8a1b03fc0e180c108b20994286461d8982334c25d46179026351c40c460f865633e4197460d814602c42d3414f829e054a073c1c701cd18064a28c9a8bf7250464d45f99286326a2fac93f1935) (ReplayFast.packedGroup 6 0x22be64e864300d20ae2456c7e304210e0644d83808eb723e43ad48ab8c9217ac5e848a990fe308a453c69b0d0a30aa452cb4d0df1228e7b5899f1ed108361068edd1dc9228680e901b08b62a5c64f46498c92227e5fe8c9c8fc31f8436845d3867a041c0f185d2827b04a40df40af993a0eb426080af071104ce099813d0361227664e80690a8e0ae244bc23f047632a2027c1bd0946029c028804f106a039a44acbd31ab22f22449c6e503da0cd2448c29310761582223c447065903ae0f280ea9057115c41580eb193d223662e88f9187e1d22445c9cd03ca17ba363c25b0d8d221e43f84f91a4e202a440c21d043d21fe22d8a93193d210e43988428df32a4c37c487d820e1cd2122c245049a0d4a43dcc9f091e333c24848798656337c19846f9987a1da2318cbe10df118be318862f1e7e3d0479b8f2b1a163ca243bc7b9065121d657d8a9315e921ce4098137102121be19f886d84ce0cd23b4cc251ac230b2313c1ed0ed10b0e0ca8626851b0a34161420d841a3bfa3cfc79f216d089e1138fe890d7089c7f3484582162112324c649193121a60848c9490cf042464a486382123252212c7c90849137e07084de90bf09a43d447ff8b9606ac2d887fe90bb153464a473187da11743984673993e1a5c339478183d21e02240c9cd09011cbe2b383b90d1d15e61f7872e86b7038c1ad439987ca15e41cc47bd954e1ef23e1c5e90f85216e2b68455073a13523bfc77f19310866291821890b323ec44188b507011a9654886a484eb02ac13a4279874e09e22aac2c90aa9215e62d8c2c82a732540a98cdf029920a664a8367105121565f3818490a73104614485191fe3092427c74b14611cbe2bc872e85d341d4174484d83d6212e03385da90932f9c3a78a2a908f2d3461e8c2c908b04340d54843830a06fa3bdc7430ef521064438380907f326c1b081ad05a920f619f82aa907715cc2ba81aa8897112c64a473d8e7a081a225c063089520e62a3850e86b7037c06d88f506b520de07f81030355192e4ee86ec82a332540a88cc302a50bae175864a906b00f402082aa8d6f2d145fe86b68f43417c17dc7a120e20bea0b3c167192920ce64a8069084d0b3e1678c9a809f013c02a82aa80a3012402882aa9063205469e8816905f39ac73481671929137e26f89d30bdd20b62c28c9c8cbb4014691900685c71974171482b952e115c64f482980d20532413c0691931209664c81ed0fb1208e45f8b5b179120863c781090e65207e64a836302a10a3e3ef879311ee0a3a40ec74f133e2352406c0af03790ab6153804d05591f9e64d8f290b223ccc7a447758e9e1dd23dcc7e70f71085611e821490172bcc6a88ae88e77310439d4809842217ba251c2db0945201e34486768f672a7455081b0851f2a843d9828e8a5b1a5c1d1852c8e53184439445879e9e161c7948f32900b115c35584aa90070cc466d83289003327410d8d1708e91ffe1d984550d1d1ff64cb87ee8ff7326c1b182df0d42031416847f58206176a3f9ca930ed51fc63a182068fdf2c0c3a788128fdb2a4c075caff15d503a607480eb03551f0e2f381bd17721f0a3f5c79f21691f6631e821e869b2bec1a687d8873f0e7c0de47e99a2212323eecc9f07461f523edc14b19b205323eccb0515f612323ebc2250c3912ee25e8d1709751f5664f84911996122a3e9c3a303791f462a68c9c8f9f01a421047cd992a1f2e06284bc8f6f32643db87c9993a3264030863d08ea00e41eb47c7930e1e7440847c59216317461747c3800606fa3e0c9f30bdd1efe31e8c9c8f7b2d4c35f4231993208c466182328f771f943dccb0315d51ede03484248f6b06542d147b197ce2f52300c2b30c010e4e3a783928f5f03140a647ad845200fc0a547ab8ff20e2a3d4cc5d18451d4622980fb0a821d423d3cc5d04551e965818aec80fb0a9c03e82aa82bf05740af8ca8873311541dc83988ef7223c5f088d48ec71b8461247418c2615c2384c05100920a921e5cc5d079518ae64f862b090d1c1e64f80a90ef61a5c315cd250911166664f84570d121222218cc9f18821d02175c76305d50b8e384876305c50bc62cc82f085f71d8c21842c985f618aa141c70705050b0e38382c2844f1c1c16442098e0e089a0efc20905f6077a106c2fb04190b1e17d8209058d152617d82090a91153e10482fb0a9e3d6215ac2fb04120ad2089c2fb0412044a29ec5990a7907362cc81cc8a271664289464b8e12192a174c76305d11e8638490a68f3f1c2485447978fba1f840d84433962610ca1d3c9df074e327a3c8c3630c451e3e0f381eb03551e3664f83a50a2a114c244478b8662338c199478985c23d323c3c96912ce06fa3c2c1bf0d7227ac5cf478393e21c3a3c0c637035e087a395cc5d187a1caa3bfc22d19f608d23becc9f08a60d4c1f4473b95fe1cea17ccf3f05f23d023bdcc9f01521a5c2434779867e183a0fbcc9f205a110c0fb42cd99361ac40d982cc8eef1ae45a3844c8eeb265c46a477386c603b419742bd84120bec76e82bc8ee32bfc3f18aea8edf2d346164439887210ec654476d96422bd23b5cafb15d51da61b083328b27164c7fc8fdb1fc51d9e80790110b263f6c15f4765842e2f22173cbe70df10a0631e8649041f2f7c5e9400b85f60b9c1408edb0e42083c00542818502002a390c7211d8d))) (q (q (ReplayFast.packedGroup 6 0x12f22a4cb470f89107e869841e85073c542a4865512960a0a404c0170026224238dc015001a1c6a2b4c0e311150b0e06e80e110110aee06c892a844715a413182c28413088c104403180620aea455c9552071083610689588f2f3bec4ab46b598ce1ad464d4101820232523c0cbfd12e51c6613087188ba71b942e944df81ba137a296c021003a14b20e9c57503a51cf65a589748e632fa4455472f8ace1cc238ac781193109b654c871483c31154397413380d609b208bc117026501160f080448d8f1e5c08d873c813302cc04c447383aa1b1a141c473050526f605380e692a332540b3895091eb326c44d88f50bf526ee3ef89b98fc606c21d4cc9d05fa06f41d48388935f2c84405499b867a099c198414382861942067c513083d033606780cd1951203640684c088672f8c4cd84328b3f39ac0b68e68841f2d34107441f839a0bc4018859f0576107c14b492b81be26ba494c5ab19d61692022c103008905c61b3833482df05bc0b841838dee24ac4948182936711ec5e447db839204ea3e5c9b319291e165a28bd08cff1f6c64a41d383a619fa314c5450f95043e1b8814a81fb06440d2862881e3043c07880fd0f09179e2f385aa92eb23d44ba45a78b4e34c42d04121824220423e1cbbb0f8526de1b1835891c305d419a415f82be325215bcf61056d20364708039101926d677c895692b7403c4ad49b386e2095a4d8c8670fe5139e62e83c709cd26be3ef80ea929b40d4824479181da1e422eec1ad0b350aae4a685dc85530aa467482aa935b06d411a49ab82863c7a12cc22504b1269e1128b988ca7050c32949a588a6268e1a984f0933b167c20f47678ece256a4cccc9d075a10dc1c4499380a612fa4c8c8690929263e002851089e3130425e83ad09e10a367ae828c8133026404a48b391660daa0b8c1711951263606285b287230ecc1c84989968a083a48cc2611231040608080c1029515f619e82670af9260e2f385e903791cce083873293031d2c516497f968a2ff41074975913621024b9cb5711761ec233fc2770cfd25c6620875a8fb703143ed47b58d0e1ed24b6c9cd0f8125ae0768c9492d31f6c64a49678d9213d205cc0b903792596133825b10be326a4b1c1950ac10b2e1658c9a92c31d3c5f3814692bf041c37f482b86ae0cdc198481588d220aa0afc15f02a904860908814865709a4485833d0655257627184a48afb0d9c2be493780d61dfa44ccbdf17a91d9e7f88c9d1fca3fe43b344d98d6a1aac26c473d842e1cf40d8444d8d722e8c22689eb113206fa02bc899089900960128056914320dc64a46598fc61d14408458980ca1fd224fd0bd2182127a15ec589083d042649b81090579153e45086588883228422041df8212077a163c109126e0b1a2a4c109126e1522239c109126e153a15ac1090569044e0848112828724dc239400b926e002c7898f26806300c40a1441f8062107a4adc8a12049256649b8f1092af24dc78749559142409a4a9c21717a9176e44d8b9880af015c2ed46f7929a1bda022c045006d254605c814c8347068c2b0494f8fca25f24a5c2e11e51252622b88a8928f0d4c64f46679526199a4a2c69f0d5a225a4a1cb570b91214661f885092830654466493f97c22f4249ecbdf169a2f2a2a5c54b0011214e549885292770674466465d9fde19747f8403180624474633911e806300c464d47cf8f9e327249ccb57185509165f3840a8487090c12281408d331a1434d86991afa30a240cc8151a7e20620edc1db193119fe0c9867e926f3c141348f068f13326c7958f370f1124d68028a7b200d24ce2d58cef0b4d21c60b68870926305b40a642af89460aba497c03303790a2e586828a8e331aac38c47eb8fd64312496c3530915195632a8282924f1f8c5818aec924319ac64a491b897e335c26049118dca244248bcc9d0a9a01a448b49198d56166a48bcc9d0c7a0f7c15c4913820616c20c4c1950311244608386fc85ab128c16a4909921204267148e2b02123252165c0c505951c662b586df08d21c62484c1131ca911463a28b0314610a2e3a28a3083970cf4133828a82d705ac22881ca871f031c062838f1935241e0de83a306f11f4e3f186d087b31f4c1a983d90379240e26580bb0c3d0f6626783d892031ee40838c9491fb0a347a48f5c91f711540d548f7810206f2478c45711dd23b613386e310f112e625b8d2509710d6619e835885f723b461141f783ee0bea477c3530eae12f405d81bc8e771cec64f48a38326168a146c8a305190a0e4518282856f228c15b42239146088a476cd5d18590eae1d5839091d32d5c5fe8bd291cf16c430986088d030d841944105820a018c2ed467b8cf61a0444b48e59606120c4568aea903f3254062881e88b7116c54b8c9e8b9f06cc2e748e18982011c25b46b38d4e1acc615450f8a2a114c28746c7867a1b1a46fc38b038a1ffa46dcb0d0e9e204246cc45308b62baa1b5ca9306d5234664a80690e091c6e0ce833d02ea028415346018336175c2d445879e9a161c2c8871a888f32540348154865b0cb42238600919b1a5c15348c99526327a463ceef11d63bc232fcb991aea2e6a24fd0d321aa127c856865e82774014803813b088923164cf8878918700140df42df80fe16aa165c36305950b6616f82d9195122ce4818905036122c680284c3200d) (ReplayFast.packedGroup 6 0x6222b4c4f913f110ce54c89be87fb30ec21943f981ba15a2161caa705850b16053845484b3096416283fc8027096c64c85090a162d5c2e4801307f11726340875d17cd0fe65ab871087ef263464a40139932142428583f707f217241fc83f709b6004a2e4c70b0df902765fe889880270fe41fb8c99013a004c4f5450397fa254a061c38b0b910276281850b0cca0274061809501560e4a533c6af0d42225a532c3531235298e62e852694c30f1c1e54a5f968e215a47bc233005a23da1c4cc9d0712331c2144a5d993e0e9423f4a5b933e262c1974a59874e28aa522c6e10ad61bba20acbe70e9e105250cc36f17ce291246bc8eb11ad24a61d18928942f286419d8a1710e5295e2b181bd099e0e8c14b4a4f91fe30fc6154673993e0e943394a4d80c20d42524cc9906ce14aa522c8830ee928f664a854700d21eb2366c6cd0bd91bce19d89810de528be69f8a2e9473085c3f04a299932108421281c7098706fc2618980944f2ff45a28894944b2d5c3e0402d846600b410f456d8ada2f3250fc2f7045b33d4116448d814e132c2464789993a190c0348789115d0b5616a8c9a941f30f450749db852620dc37f42a9814e0aa2388c8bb0e21267664a80c509c11f065fe8894896f1a6c3448c2a832f096c19e819681df005c00883030d5612da072c0e501de130a105c4f90a8a2bb20b9c2670d1201f20a4c1730292082a331c9cf0f8112f647c8c5d18550de60de83a106f10bc627c8b210979033e4ce80cf0cc6276c1784a1d815602a41c94a0399360314167453780e601ec3bf44019526327c1d18a0281d3325407481ab00c6055201cc03908010e7e5828c9f06a611542488537073d286e64c867d037a06a411842d783660dc416b49f5869206c41c584d68ba32a4c2e84993834e27d239dcc9f15261cea446c38b1119228e30a88a2927f0e2c574484b9932076431e89ec893f06d42fd40cfa17a42cc860849f21b2033a2e1cc990c7a01a42e147e9993a192410e82b90f133474215458197be28aa2b6cd7b179508862b68a77044113562c084d480a7075464c403f80a600fc25e45878f1e212a22acc9f0fd2122a0a9cf1d0f123ce42c34055803e006405d83530979011e64a80bb1326054a01ec03d02a6014c024848a807b00f4023848a809b0154026848a8773077449f415988aa0ee430e40e7899602ec0ac80e693c332741de8541115e0304386468d8d1a2782507ca93184928365f08bca941732542a3810711a1213e535884e821f325405f810e820b06ac332810493d716c44f546bf993a10ac69083888c4327c435f42479dde3bc464c8621048d2826063814a8f53242c3d44a0798ba1ad464d80c509c513ae4858c22890f122c22d848b090e2c0c2758aea940b067c1be44e5953e1392501c87f098e1f524fec3530fa927ce1b78bd48ef309a43bc49ed847a018423e477397d218544744285853a0a1443c41cf8af6073a381c33f04b61dca26fc4df036115b63818a79044104f609e83f10fca1fca1d7c445075e10aa09ec13d0ada1fca4ebc19b0bae169246dc54d04a104f64318c9500d21f2c3fc87f7027a2a4c64d890b079517261e686ba8adb22ec4fe856d027a19fc64d8b570b9115b609e856d1316236c3a78b0d0f36185c4eb863d13c915b62b689ec93af2fa43098615028e235c09481bf13ae28aa37dccab0df627ca2aecc9b03661572500c79511b527fe0cd89fb0b4127f64318c9500d21f2c09e8c9b16ae1722222c44f088904f64fe898b0fca07b445d8aff0ad618f437086ef0c122fa4309813c8b4f01e403985a685bf0b7c2d149fd90de32524fdc08500f208da1c0c34907010bd60cd82f50549024e23a8093057127e61128a4d05710bde15982f693e72fd45ea497388ce25ca21bc43713e52556549895493ef0dd400449f583b219f411b46f58e4a231c0df435786ae1bd24f9c3ad0851170e1b885c292972d244a549ef836a197a09ec8db0e9e1fbc3cd814711ae061409e464b961a192a4f6cc9500d22d742b785c70b921f2c64d493991fe0daa12ecc9512a224e20c4c25d031127ae0d584db031127a6586874f1455279e1b88c9a93cb07b43728608848f091c0de407f80fe0a924f0c2f3054920260c781a11011277e11285ee93b70f54869437786e20dda0e7c1cf195527160f889c493b301e4042823085ef06d410f42f385ee0bcc0de467f992a01a41b8867e93ab294c52689748beb17d42fd8d5f19352746033821e93971a8c654454b8d46152a4e4c61b0ab121be37080ed10dd028e04880a3085519fe64a854d0cfd271e030843d100127160f481aa93871d3c5f38a2a938301a42a3889d14da10d2437c1ed06ce21ba4a9cbdf168a254a4dfcb5f0f0526ce6148d7d1849266e10b89b292eb2e8c6ab8b9e820332541b38100927305b40de46558e96204a163c90b18ba24e2141c283058e164432a497387da0e42458c13b038e22c204cc09903550a5e30a819d0d2e16b2018c031052d253e4c3894e868703b41a14959908a0eea4abc2271ff91f6e3ed88b092ab30f42a445dd8d12115c1e841cb83c6072c66f899a84ef326c35582770bb9252e4e987c092570dc4062854512b905c641b8170895b1e5425647e78fce0a3241cc3dd10710d0e1a181d502e1224608985529117404c455457d83aa15f23e2c4570282)) (q (ReplayFast.packedGroup 6 0x196405581a3063a0c9c2ac8c9f0eca09642ac8c9f0d2e0c8c19383ab193a218c18e81a3097e3254076840917fa2bb427c8aa71552116c189839104320a5c4c38659124a32643b086e6852f0e2c4cd81c5106e022427f8297033e0df212cc69708122ff4576830b033a0ac423c89870e8a21cc64f8697154e2aa460f8c1d0466326c12c83a7074a08bc2288a17146e106212cc2590b46021c2f9844c88f32d5c64a80ed130e0fec32c89250b5a11e20e7c98d0d8a1b740eb86c317d605ec520841d0926073c2038a5c839f28c41d3825909162edc26681ce88f312f464d43fb8756327443181a3192a03b45fe80ff15da2c645938aa715520e2c1a4899b038a0c341fd891910b10fee1a58987154e2aa43f786dd03ae1d3c1e4817b1955096614b84e3126508662eb85b90b6e23bc2da802c834f1d144098c99192a2bb427c80c5031e2bb427c8c9f193a1d143b2865910e602ac12c81a706a618442f68219039211e419d88b90d8628b40358bf10a6e168a12ccc9f08aa121c48d839d074609641fd46578f322062303c799037d17ce64f800302420d4c05584868b5b156464f8327063a08cc04586b51855138e3628bf1111e1dd2204c7730811069e64c84cb098e090c0de81a7117224dc361418f992a0174498408b897e218c1d58c9d192a031407681a315da13e418e8559193e116c191831309c60bc425c808b106e07140c7838b06a61d1464c805d102609740a6455990c61fca1d5c3ab10c62c0c241817f042d155e09881be8757156425f81a300520c74431830b192a03b407f85ad0f760eac26a88ff129e261c58188df0e8a1f4c4098a55023603f459e855702650eae1d58a1c8b5b1fcc64f455990c62c0c57644d597ce28ca25fcb0310c61ee46b88aec88132c0c4c5874f10e610245f48a2d0676051c45a88b9085f0e2c3dd43918d0a0c520d1c1a3193e3254083842f01da262c3c08c9d063a218c18587a516061ee43f7839302fe120c6b8887f01560e441d5883711fe1af40e280fd07161b1c59e88db0aae04ca217c107074e0e941ce883716061ee45f381c5085e0e2a202c82f0e4a263c12343e38c261cda1d5c6971276281415342338d0a115c11943978c2618f430442338d5619da042c08500f208ca179cc99047a2932177c39d12e50bb64f8840507c509463a788d4842b0e5c1d5404b809608520d1cc95020e26c20c7c18f03450666179819905e60bb44f6419993da0bbc0de403b992a2a7c2a68a93193e2a9c5548c19183e3074610887f0dc200ec1b78b0317ce1d3c5ea8649033228b45158a47074e135412885f30c0e0fd4149821d19320d9c1a8821f00ea06d425f86b30ab112fe25f8225173a157c1be881d10f1094660f8aa7155200ec1b78be717aa2c0c3a78199145a291c64a854d183a08743a78be7160606145ea864904a20ae41128c9906ce07b410f8a29036a05245ce455f874e067c5b9855e897f32542a68047097d15661de880d0d7d12fe22286be839719245fe880083330f7c3708c990c7a07b43098608807700ec64c41938d0a260c2f38395033206f201dc1d9192a18f45548aa714921d5c3708069153e15345498c9f06ce0d444df81cb192a01a431e81d906ce0d445df8bfd1526327c54f8683192a0d9c370866500d2153443f86850dde18541fa803b192a15345498c9f10fe00f43d683a701fe08bc46f403b8cfa0e8c1d6848b097e1afc01d80b1032615620e5c5ad042e072a2d6c683192a307c60e887f17aa1d7c5d08bdf044a1f5c0238657130624a433e4193832616b22f3c3a30bcd1d5e0ec8c950c7a2a7c2a68a93193e306460f8c2110fe1acc3ab89031492286a534cd6514590dde64f869b074a18aa0f8cc9903e2018c1bb4303907606ac1818a3987360e4218ac6a70629222637081ca90a32d1c42842ab91120aaa3dbc7b71939039e5ac80e680870214497401181ee010c0084233993208cc6638234946722ec2b64a2f945e0dbc2b64a2f96b22f4a50ccaa715520dbc5e54a098dae152a503c8bb03ba1a0464c492d83ba22ec64c836106650d1e1a385ec8cc723dc0d481bc82e71ecc33140b380fa24b204dc0a902e5025604d80b30129126624c84ce93f301740aa492b8d2a225a2d7c5510b5d186e30d830d1255238619e88e093db18b431d8ca88ab3172c2ac44d1873a13424e5cc9d0a9a0ef445749c983b61924404473f8e7e1d6410349c796ae2ff45e4476581ba03645ab8bfd0ec917162e2821e90af316c42b8d5d184526fe0da8824937b22e4361497b817a26f23c8c86712f60cca381c70319fa1e4227dcb4d09f5133e0de84cf125124660da889b1936246464c465f8d6a1a9c32f498d8d8a2352436c33d10d902d605680b50b41150e36c8542928f28bc51946bb87161aea2a1c54300111efe4f887be8d3b1a744e5492b83b21cda25dc01f003221fc549894709751c4e3008d1313ad161e17087131935143e2a2850e8a5f2c5429743819256326a008c0110b0d036e06d8380820b2714082496d81c6286246dc0d9147112362468c9e80ab2a7c43f8a9300aa327a44ccc5b140d0dde1bb8c98901327b464c462196921882331cb490cc51fa65fe87e8886f10dc64e46fd91b63272007c00f101119961ef89c88b93271c64e40e7951a25b2052c0a501cd135623784d48adf0acc50441898ade) (q (ReplayFast.packedGroup 6 0x56e64a815b13f107e633e81f9074602c42d042cd993603143738d010599119e1b3846b08ce1e3c08382e108d2114c64f80690e66250c64d825689cf15543cb8edd0aa510a60838367065108b61168c98878f1d3446b42e18dca09b61e78b5717ce32743e888bd0dc6338c1368be716ae2f4c2bd426d993e09b464c8c9d034109b664d84e704da225411286490a82273464e874f161a022c51a83dd08510a3662e83c68287050c47e828d05c2194a2bdc509079e192467187ca88f33264034836700e900762a0801d075a11e220ec57b083a30aa3e8cb570b211f2e64a850d193a150464c8c95141620cc44e821d06ce02ec1d9842d0f1e01d23d7cc9506e21eba3dfc6490c7a2f423becc9d0b96272a118cc99048608c2363cc9906ce1b1a26ecc9d0b9613740d5425580d20952329cf290ca516a63a78b031459012664f84530efa1b4c02481bc8b0716a468985a48227044c3cb8edd1121077e2c181de8f2340544554227844e3ffa2dbc86b0b6d0a367a5828c841b08347904651841a3c8a005c20d0015042608486508cc7042478f455592121552164c9090591044e08985548a2f075428b40998b8e0262162c2c5193d0f8e3318c98872f0f7c1cb43038ac60f8a0f4c37b060506360f4818c8e7b0fc439e4785952625c22f9c5f319311d7e3af8c9888b72a7c22d432b8dca0caa3abcbfd0f09170e00f85c2811f023c64d40bd953e02f21bbcc4106ed1ca61ed8a388b5f1f943d2436d86da16ba04ecb4501390f86134879080230f8400847278d6a280a06dc90d01b507d608183eb03ea00922ecc7571931175e06f896c8b5b2a344a5400f83ce003a2cecb47097916465f38bca8b07044c16444bf99363ca42c884be8a9f23cc06f88b51106036a21fcb570f5110a621f84288a73267c43944c9993a0eb4306842a807f325405d803f029900be01781bc89432ff44c442bf8a9e0a0c15f449796061f940d3437599320acc0da8a1e816b0e8c05a848a86bf16b464e41cd97b61672067d0ad21621c9c28981cd019e00c20aec15d193d05465fe815082bb131c3ee4151974a2e642ec85aa80db326464f84570a721f5426484c502a219dc036806f0b461694308815d00ba0d7c1ba872882bb32644ec87bf0b05054624b86a3094205440ae83050e520b7a2c1c9d90bd2175c3248974801318ec00441a1992a01a43e5418d831a06842c185608f8f327c22b89fc8eeb03b439a47738e9e21ca3b2c2dd099625ea366c6e11009094e5538620829f02a4466409984a60262017c02f006a053a34acc99112e0764118467390ce1f94194447f993e149433940a1993e028423f451786ce23821a7c695069e145c366474787be07b41cb45778aee1b843a3475f80d20f5a3abc1d90046007c00d863714351d463f287c68e9724e46be88528a031d4c280474784ce0fea1e3c3c718451cf637287508e6f1d1c40b40cd97ea2f645ea40cb8912123c06580cc87f7115c1fd46c7993201a4412422d845a087a1d0c3a103791b0e32483508d7b0e2c1e5424b993a150412546b383aa0e12353c6e510f91a0664e854706c916f65ab896488b7116c54985bd1235195e64e83b307de0ae231ccbdf139e28aa319c78f0d0117ce0ec87d88b8b2c0c241451d98ba23e45ab835b0a3913c61a98c9b13461ad427845c38032008402742c586a60b140de45bd898e327a2ddc6470a9513c664d84f11236335c11283ad13de0b522dcc3df0b910b2e35a82ca8b6f18cc31c865d1ff916d635388f08b5b01a431e82b881df153406283b301dd154e48485528ab304bc0aa4539804600744fe8c9e815b213c535874b14d1024604880ad0981142e1d6889e8657078c083832b0ba6326a272cb9d1af62e6a266c74f10a9126e5f3849a897f3cdc7a644bb90d21ee46b887a489372c0c3a789610262210a243c5bb0b7e087a23cc45314c9115664f84570d121152226caff0f3a206a205c5bd0b8902f605e84ba88132ff43e887e88597317416543fb8d4e201a1d5c6490c7a102a1c8c6b50d5630aa1c1c9870cad0d9664e83b5115d0b6e16d8c988647209c4df4313975a2d145ce405f80be10aa185cc9900d232640d782db8c86087a158c74f11a50a5e2e1883682e705cc0d8425980d606d44124051906a01444144219922a13920e7cbc90c92087a0d3caed1ae22baa0d1cbdf0ad905ee3d989ae826f22fc39e41298c922202047c2db06c902365fe8bc8811315044d2402980520434044810b0b621352014c029117e23041c587b880533254081808901fe16c44e38c9d0a9a03fc19183130936192410e821f00e220dc014808d057100a60478029035502ce64f835308a9017664c8353005a017431d82430efd02260d1850b0111022e586838281131ee419384bf0ab2327c1d581a300520c4c431830b08b62a9c044896f12160f3464d869704322c0c04586b10d5e069a044c31d0ab2327c5538aa908b60eac64e81a310c60c2c0448b03039d022610c87a51632022449d8a1c8113325464f8697063a218c185839313161fbc362874f143a04dc13a897d119a25043d1817b033e20dc29c88dd011204a443880b2843303b464a41cf8ab2327c5538aa908b60eac64e81a310c62bb45938b19192a03b44c384090d2e0fec3a287650cb2204c0558923123e073c43183ab193a3254076898707f6) (ReplayFast.packedGroup 6 0x5be64a8c9f0fca261c0358111064e204c14986db02aa1a2c0b74235847208f44a288ee824b1f940038b15192a082c0a28cf5056601ac18e8007162a120c3f28aeb15da327c2918d110a3e0514341823b14a2292c092863713da0b94088868b0525049603583750fca2c545768a51192a082c0d382b3024a1c542b182350c3d0c7664e891707be17cc33283b30f6e01c441b82f181762342172cc5d07160d242ed42358182186a0c1c1a715da13e43e64145800e2c5464f87e50566261c03581d506a2118c11a8649036a0514274851909e6046c159806b16ae1c742b78c9b18ba060c2fd4145828a01ac15981d506a219240038b150fca045208fc11f0ab105160038c9f028a261c3f28b150a32046c27984e900d60acc0ec846306a219243bf81b516ae0b9427984e900d60acc38e42e5993631740c182e4828b01ac159849f193a1f943d28a4b09f2001c58a8c9502d205140ec83510c921dfc0da84630b8a062c06280290295046e08d86548317103c0358c9b18ba2e641a4875908a2062c01486f705cb15bc2fa4145800e327c28a852300d60acc24f8c9d03b2118c1a8862d0c7619243bf8b15036a327c3f2806b0f4a292c0ec82b316ae2e6435a8c5d193617040a2416994822bb20a2caed192a03142c782f106a605a40a041258a2a1f9458a806b15da32541058a4b078a12a208acb5715d62f244118115071504665a38a4e800f001c3a740f1992a02ec0b2853f029901e664f83a50d0a1242003c977130e01e408c8b03091e049464f837f0f322474003868307d1001e0ea82b300d60d44324814503aa0acc03583510c92118c24f862d0c7632740788a31145a0e9c5f48d65000e18aa0a2cb57179103c619d8a3b028901e64c38119193e01e434183e880f3123c1bb807913662a9c554821680f30acc03581d506a2192403c848f056601ac0ea83510c9218941bb8463136608d40da8125193e127c31d862d193a0b940038b4709ea03c452784bd0716326c0e087590f0e325439380c50e160c7418f814b07ca143c27c842285cb327c1d2848880f32d5c5e4400780d608d464f83e900521a440a08339000e2d7464a815502d20d4c29b80790729001e03584bd193617041728353000e05a464a448f993e1f944c3811909921a0c277848e8993132403588bb056607541a8864916ae2f2229ccc9d077a15343c444bf897e32521bfcb030fca0acc035837f103632540b080ed02a9132637084c889eb2d2c420449f83b20f5a092c977093d0466159806b01560dfc08c812502a913be5818c9f07461a4c39c8810897f082c2da449f83aa327c3f282b3130e01ac24f8b5d160613bc5818c9f0fca01ac01484be89df02345e48c9d0c9201d41a882f30d0621ec39c858d0e462042264c1d5056600a4436449f83aa327c159898700d6127c4e38b57193a2f24324807506a20bcc341887b0e723454391837e893f075464f87e5056601ac27780290c7a0f5c341820503f621ec2aa83a7074a2c0c57686ed09f22954264849e89df1e0464e44bf8d2e1b4c24fc2b3192a082c382856f0f5a031433e8c9b0efe317424f44a980521c1205ac0b5193d11de35a84a909e9117e5818bdf0de501b654f806c88b32a4c617444d88be145441c402f8f5a00ba20cc16108990f2644585930f210eee3008906852712443ea848b01562c544c3881084f722fc5e5424f960a13bc5754213897e3c540a9419f805220ca0c9c029106505462b58396824732541b3844681d31b8c21440e390ca1e644074043993232740218c950f021a9a070c77308ed01b6581876c80871b8464c806d03da000402183bb031220dc64a406d81c603741c587ba8087116464e80dd01c60e2c5af89f10e1e32642bb8c9b18ba327406e80e101c627d41d3838b16be27c43708001193e1a1c310815100862ff464e404392ea10645cc81b508ae010c64f8457192a0d9c2b581ed000201b2021c1231426284419d8b03192a1b8402184f915e2219c39a40439606071c64a836703da010c031829310f219cc29c4043992a0d9c2b58c9f03da087c3bf80e90bd632541d385ab0abe179c0218983084e093c41b88d304f62312091c5df09f232541b3856b193e07b464e830100d61dfc01e8193192a0d9c2e780ed024608a20c9cb0309f21d3c2d483c917d22fcc2d585e7176e1f0c0218493084e21844ca88670fdd03a62b58615047a064a036c5cf01da200c091806d04fa03a20a8cc9f193a27c437086210ad632640f6861317fa326c62e80e301ba15dc5af80e113ea0e9c34385ab08ae25d42f38151036a084c0cf8001192a0d9c5118a151442177c18084f900d600f43bf89830cfa093c0fa88d305262312310c62119391afe14d84548c43038c06e838b0c4115de64e84330aee327a22cc0e301ba0e2c3dd408788b223ea03fc08700fd1a0632184788b9f03b438b432f866633f4197436d8d5e0db216ac6370b9d02e664d80b905a904ee09d882c8cbb068464c4653835603d40ca857085530b7415445f991161e4432e8ff88437086c68f842a80573254062802a84af00a40d08c9880cb32540328256895b327c54d84ac8af70eb435f455587e218f44f2408b811606c22a0c2730d9911ae27c854115e50bde370856b0c110a5e14b81a084a317e417b85f4802f2fc41284015993a005c00a870d0d01))))) (q (q (q (ReplayFast.packedGroup 6 0x19320a0c79f218d002e005862e826f442c29e4125a2160af208fc20303f1038635781788047044c070401d8046007208cc681193101663678058821309ac0c640c981920422008c619069d0036006801081b7037c06d411182220542064c4e70cc502560ef89b4800f001c12b8c9d0f01001e64d854f000e13542b5802911fe2d743d48aa9154e0e2c3d586dd03820acc2d88c95018209543c08c9c807702540d540078192046401d84d50a82001c4288aa71552095c64e8bfd12a504662e88c9e8077326c0038c3f0a922aa408c84d50076047c64e40d78282062a064c0070192135401480d70dca11ca064c0c9193613543728007187e15245538aa918ba23cc5a38c2b09aa138c37781371939032600384d507e2327464d88f3187e2d1c62e81371855001e0038257193a1e02063c63b06d9016630886910a520d1a003c7e5000e1e0464e4007992a0d9c0eb816709aa049464d80070a9e31744c280c9193e00a40f6863d10b6111c23c854d04aa01a419186c70ebe058418280c7018200141d6838d0bea25dc4d482210dee23ac3a685e100b21cfc52a893e80b31374215805900de18341a18be9078d059e0648c9f09aa001c39e8c9d0f01049664d854f11fe135437081250fee1fe43d583ca824b1354370816d1935001e64d854f0fca04940648c9f11fe326c2a780070d32059c4c2839301561e340c8c7e51176126a003c7e511fe2aa4553838b0dba001c45c87f082cf326c2a784d50c2a059c3c08c9c824b261447f8b03024a0644098416791fe13542aa88bb085e059c3f0416d91fe22ec28e816702d9064600389bc8317147c03c418381820952064c0c9193505e61b9854282ef158c35883b10baa0b520b7c55113ed051e4f382cc828b1c94463814681f32eec2f48bb90a2222c415f40d59e52326c3b3895b01aa0a0c07c814482a33fbc64e895702a105b63a1820682d319245f38bd282cf001c4a7413b8032006c09d41518b0a222a0a6c5bf11dd046662e8118828f230c1234145905e1f6a09bc11f026e0364446413187162baa092cb030b8a05fc36a411f92fe02740218216823b04744c0411b932606f208ac3a7074a251a036c7e500d903564ad8767126a0352088c957079100267f1800881e32ff444a40e19356101433140d7911e0df206ac5110505034e1f8871081a315cc17740c9952625c2048cc950176059c0a64009844e17e2003c4d5192a00243f28007130e034445d8091193e0acc0358029074a184c5ab834b01aa21fc0698b5711762c1c57c80d700521f9415980c881af326c4d089a90df5034e105871d0296326c060851d058e07043bd869b0b62034a06acc95087e023438e8c9a81a701ac1598155192a327c3f2898701920b7c64d8b030a9e0e2c0888293098e0d4c182816d1025032664a871d1606082a046c4f90a8a202a004c091000e01ac06880090dc20c9c19282b31176327c1d2856d17c2034a004c00701a20244159806b011a01ac1598091193e150464d89a103da115c3428151193a0324181831504fa0022064c6b70c26327c1d286850ad6115c64a80c90b562ff445d87e516ae2f545f28bdb16062bb45258493176e25d2046c8bb005202345f0856c811b325445d80d503d6079c5ab8895011a138464e80c103d1035664f83a501a722ec2b68be902aa32545128b57193a22540e7854d0c9210242d387ad06a20eb449740d19176261c58184150e9e2f9c266837f0262181a066c14701c103261f385150cd5024664a82b300d600a40aa874f0121027e4478016800f001c3a5809f0afa325204fc0070fca1fb2048caff0fca261c20c875080131c541864007993e001c43f84530f75001e0038b15193e002428c84f309d205144c387e5023601ac1598c950f5a1c740aa856f0cfa001444c81f3037e21941c1405589f201ac52a857a8013051467a8007162a1f94159898700d62bb427c811f0236060c64d8115000e2c540a287e5130e01ac1598aed023e046c0c18c9b09f21eec00480c901e2053433e80c7000a1bdc62e81f311ea06fc0b4838a8013001c58a8c9f028a1a0c3f2817f0b8a261c03582b315da047c0c18c9b134232540d284f9034e1eec0928cf5047208f4004806b0566001c64a84f9028a327c068823500aa0e8c33e80290f590156003806b0566047c068852f0a6606e464f81450d0608ec11f8239162a05bc02a838b193a07140db85f280130ff410b800901aa034c06b8091056612fc47789030d6a121c27d8498812331745ab80cd02ee1f944c3817f042e02441d3809f193a00ec0148675095d05de163834b083a124c0c88029193a20642b78259123a17d2004cc9509f208ec11e852f0a622d5c0bc80cd0012107458c8191193a00a40c987ad02ed045601487ad0ade19f400286f718ba0454324825082d31d14439409f82d22944525845105c90246149874e80ab326c27c8c9f0fca01ac0b48a5114960b940c5874506ea0a4c34589ec8013327c341823b047e1a7402a84c1001219f444b867b0122027c1c382990915060e3f28aed09f20acc03580290e3904960038c9f0a4a148c28f84170826101c0a28683047e2c543f282b300d617143dd81a715da13e464a823505e210845258a51024a299c0c14125993604940b782e485e332543f28aed09f204545288409193a0eb433e802905e1) (ReplayFast.packedGroup 6 0x11601e8c950072326400780450afa2d5c3f28096808b327452286e107ea0fbc28b403d805200e664c8c9d192a003c01c8b57033a18940ea833d009601141b38069007a326464e8c95001e00e4434810716ae03f404b403d892a1acc01e854d04ca098c0ba87ad06f60e6c1d480850b4103f607f819d0c4a075419e804b008a222403c85fd007a0c6c14785a3055a0e8201ccc99001e32541b38c9d00d202bc2a688330f5a00e2057cb03192a21a408380ff02062d5c3f9817f0906327c17386971606067430a85b10b460e9c4e1403f82d20d42007cc95193a153464c8c9d007e003c0148c9506ce01a43d684d5193a0f7c0f687b6801f325464e854d193200fc5ab8c9506ce327403480fd10661eb408e8133001e0f6c44a87e902aa060c3c7400f9932325401f8367193a01a407e87ad023a003c5ab803d015e0c1c18b81dd03061e3c1cd83b307120ae417e87310b2d02be64c8c95007e0d9c64e806901fa1eb408e8133015d0556324847906a200cc28581bc826732741ef86050f6d047664c8c9506ce03f420d873516ae07742c840fd801e326401f8b57007a327464a806910d2041c07f810301fa0c2418d8051012e32741ef84210b620a3c17e40fd992a041c08180ff10d2326401f8b57193a01e404b40af96ae225432480fc812f2c0c0bf85c505cd01e60f685b1072d00fe01f898b032100fe64c8c9d192a01a41b3854d007e326464e81830e9e3254083810310d22c0c5ab8be7136206145158c9f0f7205fc2e2827905ce0dbc4f188df0da20f4c08e8132807f111c3d6803997ce2d5c64e875d0b520ffc20d803300720efc3248075088a06f4285842a807b1a6c34b88c90ed100e63018424801f326434380390cda19c433786e1007a2d5c3308c5d193a32540348367001e325464e854d012d003e2a68183007e059c007866d193a19bc394854d0dc60d9c36586d70dc22d5c338868700d20c244338837051e06544b182fd036a09d444a87ed0c92327c0c58565080601e2007c833015e0dec44a800f0c921fa42858101837a00cc1a840af993a02bc080819b010a160a080cb5718ba327417e81bd04ea00cc4d64097993232541b38c9d00d2025c0a580390d0e19b4338866f0dc200f45ab8895096a1fa204bc0390dc6326464a83670d961b5c343866d0ce219bc370803d16ae3274034832110ce22540d387ed0c922c5464f8351048601e201ecb5718ba327464a80690e9e09b45f384d50b222c0c1b388b7117a07745158a2d077e15342e2808b03620e2c1ff83a70c9204a40be87b9007a01d40da8155070a111427280330856260c0de85a5012e0a6c24540398d0e317464c8c9d192a01a401c8b5703d20f742a3829312161f944c588bb06ce099c4be80d3020e282c11e819f1352073464f8459187230cc24286170ea621342dd8469020219ac0b3883b0a360cd419b81d68527327464a8547193201a4399810102cd07a664c8c9d0072034c26a81e883af327433b86790962075a147c19b0b2a160a07ec0fd193907a664c8c9d192a0d9c034854d03d215cc2ba88370836052c060878e83d3326464e8039051e07ac0f3818303d10a3e64c8c9d007232542a680d316ae22543f4864906ce099c3438069083619cc198807506a203fc08187ed0682327c1d288150b760eb412181e9058a01e43da84030b91059e0f58166830732541b380ff030509d60e589a70711075e21c838881fb01d417e847481a715ac3a340399932327464a806904ce0d9c07e81070a8e2f9c5ab81d70eba03a41d580d3043e00e41a840fd81fa262c0c8403988ea024c01c40fd992a32641478aa9154e307c1738c99192a0a3c54f8a93193e14346108aa916060d9c1338c5d193a01a44df86ff03da1b34081886710f2237c576899f0cb21fbc3b982750f4614d429d85e501fa15fa147c36717ce1ee45ab875d08350a0e3dc86fe84fb083400540319fc61c047fc82e912b62534018426b90fe2a7c4eb805e84b30e9c0558ab70915095e3f1825684232a4c15d87710421095e3ef834884ab1f7c500425184b60d8c2ad4247868210e211ec107089900c632287a105d600c202fc3bd1206111402f83d8847312e41d684a4806342c4018423590d2338c3f6422788662c3437286e115262bac3ef87e314c108864ee8bf113d105465a387a882832dfc26b4031828205440184207983e2392101cbe113e5075e64a8367147906965ab8be703ad05860d28161000e1e1464d836112d6188a0fccbfd0f0607ce1b787b082c3069464f81f902c207cc33f416183f205845ab82fb18ba326c33f41f396ae2aa4553836f17ce1efc64d88f918ba229c2008c9508f207ca0fccb57193a2ff40fc8aa9154e0dbc3d841f982c2001c4b581a516ae0bec62e8c9b06c2188a0f9cc9501da0c1409141df84d223e42ae41d78a3a2ff445e8bd4839f0d9c18541b9953e2d5c42b41a583de07b45f3856c83271fac86b85130c8a1e8417590b102a2430420f418d87f20b9a0c5c243149a0d4a0c0c0ed070905e654889de82db07b40f7856c82cf079c0f44161800e32541b380ed02c21b845f3856d03ba0cfc1aa4161800e32541b380ed06b904de5e38bc5173104962eb8b03051e270c0d381811371044e38f8124806304dc018409582261c8404a4125878e06fa018c03121ae144c09241518f3e)) (q (ReplayFast.packedGroup 6 0x327c04a80c50a1a2ff45ab87b10b8a22dc45e836f071600043dc808d0b6627aa050c6a717fa2d5c44a40959936317464f8c99192a0d9c012800f160628940f6850d17fa2d5c3d885c5116e22f41b789f5000205fc4f88a1510422e642fb81b50646087c0358300804b003c012878080cf18dc36c86ad02dd0096007802517ce23a2012c02519323254033800f028e089c64c8c95004a1a9c4d88734804b003c1e78095193e1a5c64c8c9506ce019c111856303da143430185f103c2180441b81ab004a018c3fa835307761eb4053888709160e9c5f38500812b003c04a80671932088c64a800f0d4e1cd4434883716061d3c5f380010f4a28b451f8b570b8a07ca04acbfd16ae2252033c00f00ce2ff45ab889480cf003c64a8c9900ce1a9c3c040938e9e0332042cbe7145d019e64a8c9900ce02142e88a930b7a024a042c00f0b8a02145fe8b570b7a2a9c0f94093920200ba042c00f00ce327c512833d12761a5c64a8c990e36067434b84d101562c0c3a78a1d005e21a40818837102216c445188cf14b1019e0078067152617143f9825703f1019e00785c500ce2ff45ab85bd154e07ca033cc95193e2c0c007850d0b8a1a5c64c8a2503da0d9c5fe807916ae07cc5f38849000227c40bf8aa7010a0e9c433808d0bfa17c42fb85a3032a06ac3aa814b043e06d41e2404793aa11844058927071500565ab8bfd0b8a2c0c3c081f3005e21a40bf400f802a32640078539192900d619b824680630e9c4a340159932003c1118047192a326464e803100c2003c00a8643077a153421580351362048a023cc9d192a2784505403199323274018800f044632544f08a0a8063005464c8a93006207bc0f688e50b2100c600a8c99193a003c32189b1192a01a41b380be802b003c00a8c990a72325200acc99001e005401882230e9e2f9c64f8c9d0e5e018432183bd08a6011c10d81ab089e28b408a8b15014100c664c8c9d002a01840078643006216bc27c83bd0856113c028cbe70b5100c664a8c9d0a9a005409d902d1fe23f6c7aa8e3f05923c541068c990b3e395404a8153056e0d9c13e82090c7e1104007822320d6018464f864307aa42b41de8443030610ac3be803521be109c25d9041006221a43dc8c1f012d00c6018805103aa0bca018c1110061011e64e864300ce0fcc1254015802a003c64c85391929005600a8c99001e327464a822313c2282a00ac0151932327464a8069193e1a5c00786430a9a125c03c87bb10fe240c1b3822d0352053426740159932003c64f80af192a0d9c1118c9d00d2190c2a680b9008e00542e38a3d0a12028c0498b5d019207bc2c84047992a32742a68c99001e327c057822300d2190c02380a316ba034c0f7859081a732640078c9f192a32742a6864300d2088c02380a306ce102a064c119037902fe64a8c9d0a9a2f9c05f40a3993a325403483670d2e190c5f38b03109216a41d389d7014502fe2d481190145011e64a80ff020603d402340b9815e32541b38223017e005439985c703de07ac3c78175038602e205fc0af192a0d9c11185c5017e159c41b841b03de07ac0ba80b8817f171464a8c9d0a9a02bc1b3822300d21a5c321804708361eb40f781eb07762fa405c8bcb02ea23941ce826b0b5102e6378860f133e1644456849a808f325464e854d0d2e20dc25d87b9076a0e7443f80470856275c1dd844517d216a2057cc9506ce088c64e80690d2e158c2a680af0e6a1eb42f883ba815f327407f88370b960d92051cc9d0f5a0ebc0de408591ca1d7443b407993160642028cf151d8e139c78e80c9056a23f417c8f15028623f42c38144809f20dc1c2404997ce2862022c75d12b100be19e86b280531b84069400f992a32742a68c990092079c014800f1936327464a8069008a003c64c8c9b193a00a412d8c9506e201a4027847501260ae4364802e808b0f6c0224049992a32742a6804916ae00a464c8c95001e326c1b88c9d00d201441ed8895025206b40224051993a003c0148c99192a01a4027847501260ae464c8c9519360dc40348075005d0116022837a805f10f464d825b193232541b88069005e02e407f8103035a0ecc0d5404f80922d5c3248894809332640f6800f16ae327464c8029192a15343098c9d0c7a0f7c17b8c9b04b632541b880690842024c21e84770092096c3098c9506e20e9434b89ff009e00bc18480ff0206239a024cc9f152630b434d8049033627ec4ff808f0b06103405f85fd0fea01e2024c25b192a0dc403482fd005e014407f8103061201e2014c00f193232740248c9b00520682025c3ad08b501260078c9b192a326412d8049067a02bc3594049993201240ee81ed16ae1642024c00f1936327464a8c9916ae02145f3874f1936096c64a8371193a01a431e8189160615342668a2d0d8e01240da835f08ea024c21287c9044a03940e38477026e012c2724085810a025c43381a0810b0b84399404b829206fa024cc9500d20fbc2e58045906e043a01ecbe716ae1d74074403993320b12007cc99001e075401c87e5193232541b38c95193a326400780390a9a00f4022804b058e1a6c4a18b5700d208a43d68097193a0914324807505e610b402483ed07e613b4470404b858e1a6c64e819d192a15341b38c9d192a01a43d68615193a18f403483d70f6e19f42ff80a30b45) (ReplayFast.packedGroup 6 0x1443638a49036a024462e80a281232f7c1898b9d026e2e645d5809d03961edc0e384c280a321fc04f86fd14da11b2016c0b7005900ee19e803103c61b9443c8c948063001400780db000a003c64c833d127a076c3c58367192900b664f84c5089200c443d4005800a00240dc4005816232740688b03132e1d3c0678a25000a325464c891101c202c464e80d1001228940028c95193207b458189970e9e033c43487e304ae022c04886cf00a2326406381ed018a0d8c35881b30dce077c16b81f102ee18dc165802d04621af41f188a902b2071401d40519606265c3a780cf192a175c5fe81f300a22f9c1c58a6b05da023406a40e182fe00f206ac0e3103d03460688005192a02c45818c991222171406a817f193a2d5c5fe81f281ab001464a80d103c60d8c434835881a302c464e8a248163001464a80c5193200cc50580b101a2216c05ac297193102c664f8a930ed5024664f873b139a22ca002cc9b0012001464e81a4800b326c64c8009000a32541b3809103da017c3af40918012326c62e8b5700920bea02fc99716062f9c266851d01c222f4089405594da16a2002cc990012326c47c8b0303aa32542a6836700d201d462e80b5193e265c3a783ff03f6080410280cf04821acc3c5886901fe040c3fe877302fe034419185b10ffe0e540e28aed0362024433e87c3000a02c4155805f00aa232c36840d196ae025a05aca9318822d5c613409f960628b44a387530e8a0e9c1c58579038a06ac2e5858881171cb43394075987e167202fc873025a06fa022c3690a95008e1b3878f065100260228009000e3262004c009193a008c03a805f00861b8402289970b8a325464c836703da19cc01e4075992a22240048c9d1449017e1038051112a012451f880a8047008c0228c99000d008e3718009193a3264011895f1929008e4748be680172d4413d4009801201140038c988013002458680450f3a008c4cb82550cb2002a011c009004601d437180450012008c23486ab01160344334884500bd022e3718b0d152610c402f810b021a20ec4b9884503a6326203ac7f30066326202fc6f106c23262019c8690341008e0048a93008a31043ad8c9a8017175c3a78be70115002664f80090d9a002401186e100162c0c64f8045193218f40f680330d0a171464a80690dfe0d9c43c82830a9a0d44434810301fe267c43f8aa711be1d1432c87ff0e6e02ac02d8091007a07fc05a867c807b0dbc24d4033808a30fc64d88f90012008c64c81ed0c7a1b840058b03193e2f7c2e2809f08ae12ac3428a450d6a0fd43a48c95030611e443c8a4911be0d4c4cf865904b208ba011c0451932001a005c009008a325436f8c9912be001a004cc9f0012002c3558be708ae1b8c0688669046621145ae8a071795002e10380490f721972004c10f1eaa3f6c71f82c900ea3b1c2738651001608245f38c9f0066115c82090df205a011410982b70b6e1104004810f193200f464a4009a0d6036c1038b0300a201242c884cd17a6291c23581dd19323b7464a8e5501c219242a980230dea11e402f87e7217a002204fc74f132e027c31c836e819f1e4c1e040098012033a03ac10f00ea32640ea8c9500d20d9c5ab8097022a2642067d0ad193e110c32082eb0e020ba43f5864f1fb63f8c7948c9b205a38fc7f88ff901aa40d40fb9049019e064c17190cd219e03e432d40e18e9e265c3b980e310d2048a03ac10f193207540748c948067038425d803303423262019c0e11606069c3f18c950976011464d8033021e038464a84bb005e3262019c5d7024a01440bd87b30222225440581dd1932192427c806906ce01d41a888330f5a00cc22281bd075a10aa08ac2010d862252070cc99008a0454070810f03aa03a464a40e1932e1d3c5f38961192a0d9c2a3810700d208a458180e301c1045608781ef01d23252088cbe71795043e45d8be70ad903f64608bca80a7119422f4045992a3264022857d00a5015e5d6805681eb1d3c4c586ed04b22042029cc9500a6003c64c80450fca20545a28bdf16061fcc0bf85c5193e085c28189530d122f2c1b38c9d043a07641eb868316060e4c12c86ec80a7011419e80f500a623b464a40f581ea003c06d40f5808a222464a40e596061bb2070c4cd0aad032600c80c881a72d3464c8367020e296c5f381910eba10a2013c74f0fca2c0c013898b012617143624045801e034c06d86e301c2003c06980db169a32645f8868708d20f442ba857309aa0112070c0d319363174581800f169a1d3c31c85910b0201241b78b7f01c10256442809481c3243c3a440db969a1d3c58185910c7217141b740d399323254007868701a601e435340d3960615ac3708bf10e9e07b41b380d3019a19cc3258a2d030a2e0c0938773193e0ac40df88e3027e1d7c64e87a508ae28fc51b865f0ced034e5818a2a819b267c4c588788193326c01086c119e2259a05fc63b01c102e664d836104b61b22057c8370e69028e44c84768143327c34b81ab010e08541624095916e036a007c095001e1e0204acc99001e02540508c94812b0254549800f04221fcc3ef81f8812b025464c8025001e289464f8c950a1a1a5c11183670ac6184c1cc87130a5a194c41b81f500c60de416288870f59025664a800f1932028404a8a9304220aec0fc40959932003c64a80a1144a))) (q (q (ReplayFast.packedGroup 6 0x1bac64f403f99320d9c00280f1112a327432484e1043a10240c1844701760eb43c78479020100f62b9846f0e5100ee64c8c9506ce327c57f80c51526289464e803b14162baa01dc8690fbe1f8c4ce847b1129008e64a8183004500c60f78a0c805f32640f381ce805b1b8c11e40279606069a012c7e30fe10076214808b15d500563a186e88023326c12d82d105220cba005c9970e9e2c0c0674005800a099c002825b0022327400581a51935004600a800504e60044005826916ae0daa00ac00504ce002c0088c9b000a310413487608023001412d8011002a00146838c9b16ae217c0244015802a004426a4015800a099c002825b1606326c00e800b132e1d3c067801501ba147200ecc99192a01a40058011000a32641b381d5193e0a2414382630836040c41b8087073a122c3418b57007d005600585d7132e26ec01e4011800a099c64f8c95002a216c0028d0504de09c441b8010802b326c64a800b193201a41b381ed07ae017c64d8c9f192a002c64c80050d8e01bc62e807510b620dc0f6806906ce0f5c31e854d04d2060c3d685cb0ffe19f45ab87f5075a229c08f8434802301943ff400b801e002c002826704b6229464d400b8022327400784a1002a004464e800f000a2f7c5a68025003a009c00a800b1932327c64a80790fca2c0c10588d9120618dc0f685d91492295a013cc5d0a06015c029401d8fca2c0c55387bd139e007457a402584b6326a00ac00f0022327400a84a0803b28dc4a340158022326464a86a7001e2c0c5a68483001e32740188bfd040500460078011000a09a41338666802300440078005004a001412d8c9b00220c44132831904c6325400785cb17be2d5c0138011000a099413185cb002a2d5c64f8311192a0c64005800f0d8e06d412d8c9b04ce0072013c6c7036a326431e80690a9a2c0c2d787bb0ad2014462e8090804b24f45ef8b4d01fa22fc1c585bc803b3264034854d1606007464c80690a9a00b4236401d98ba05445548091154e140c112835e802b01e4008cc99192a003c0088b4d17be1d7406d82e10e65004664c863d192a07b423c800504ca098c2e586c70d4e096c64d836704ce01a42a68c9f001e09a45f8801100761b3c0db8047168e31740dd8421084a12dc4a483c3091a02dc29740118d4e18f4034854d0e6a02bc434809f0cad002e007800504d2099c12d8c9b18be2a7c004cb4d184500160028009000e3262004c011001e007400480050022003c5a68bdf01fa002c107802500120014008800f169a2f7c07e800b0716054400480050022003c5a68bdf01fa01e400580151606083c3f28131127a326c4e48979032e1aec04440258716327c25988470f2a2e3426f401d92fe327200ac21902e500460028c99004a2c0c00480050fca00440bf8b47004e1ea4554802f0022009c64a8c99000a1f940048b4718ba242c6158b0302fe1ea4554801d1152005464f84b703da0d9c3af868301e900be2818c9c804b00940034027800a2c0c3f2801102fe019c64c802703b2326c64a8371000a2c0c3f28011005e001c062808f0dce005464f863d10961534034875f04721a8435780550f5e012c15481651255012e08d804b0f6d019e64e84830a0501563f28b030846236452984f0804f326464d8c9506e2001458187e500220314047898b17e21fbc0138c9d0c7a153403487af12a210b412e804b8096162a017ca9f15d500565498aea802332640028009002a3274003800f168e094c00887a91552140a008c015193a2c0c64c80050012001c00780ad04a62d1c3f28c9b192a1b9c03380151932001464e806d000e326c0078b4704a600bc64a87e51606236400880550a0500460088c9b018a32641b881d9017e0e0431482cf0a56131431682d880cf327c2598a93141e277443a879b09b20f3435c859b051606d451f8a37081d015606f80d9018500be64d800500da001c00787e5160608844c58bf10fde327c64a809311b215141b880c5116a22e40c780c312b9005664c8005000e32640028009001e2d1c00a890b18ba1ea46158aa71552007404e8c94803b03943a7898b17e22df44c64015801e0fc464c863d000a002464d802f03b2202464a854d00d20dc423e801d153e00540368a5f193e01543db401d847e08ec64d8467017e0e0435a86a109ee327c008801d195219f40b2876480ab1a6c154402f80f20012016c011193218dc1de83f11382119c0338b0317be22940fe8a2d005a0e9c3a98055005e06bc082409d820e0d9c19e889280ab32640ec83bd0c6a08c434a869f0c39005662d8b47187a2a3c6164005800a003c00a80a3002a001437280550b8a0272051c26d01b502760078c9d00620dbc04e4055802a1b9467e8009000a003c5818bf1193232542a686c706ce01a40da8055193201a42a6863d0066027c32b80b480ab326c01d8b4718ba011c301835f044a0242023cb4717e2141c023809f16de1f8c3d3403b993201a42a6863d19fa2fc41de81cf0306172c3be80550869005600a8005001e325401d80d301b5027e2d48a430f4900ee64a8005001e00540188c990d4e07b404580cd0b8a00f2018cbf1139e13f2017c45d0af100560178c9d0076326464a8014805f3264018863d0076078c5818005067a003c5a68bdf192a153443c802f06ce01a4301886901fe1ee43d2887f0ad2) (ReplayFast.packedGroup 6 0x143405c89670ff620fc00581ab037a129c01a8837006e029c3b28013081a10440b180ca800f326c0048001193a326431e800507be172464a854d086e128c062835f07661f3c00381ed06da096c3fd883f006a013a00bcc9f002a326464a8367193e326c00b8c9f15262bfc64c8001193a00cc64a80c506ce00240f6854d00d218f432b800507be10dc620879d132e1ba42f18187106204843a98139037e1fd40e4825d02ae03fc4f54017801e096c00540158006317400a800318ba23e4429401589ee003a005c0090002327431e800507be172400184f710ba10dc23b40018002002c5ab80118006003c25e8925132e14743f1874316062042005c00300022d1c62e8bfd012a2f845ea88bd14c60e2c0a0822a8003326464a80010012326c12d800f000e000c0f68361018a004428680270d2e00141d28613004a002c3158b0503120c340a38b5717fa17f42b8829d052a189c39382d310ce20dc0da88d9134e1a3a005ca930015004600280090c26003c64d825b193e1cec54983a7004a002e00a801080031adc64c8c951936096c00480b912220624014850d0002002464d825b1222000c5a3836103da2bfc5498c3d0d4a008c00582350ec62bac1db89bb022e221400b4001803a00245a380af17fa00042e282028053326464a80091936096c4888b47193e2bfc5498c3d0d4a002c3b18aeb022e2ff4354401d801200140c4830d168e0d845fe85fd17c22f5445e88b70716023400e80a10f7200aa005c00903da002a013c009000a0a7c151833312261d02008c009188208d44d98011120a1ad41a2402588360a1419880ff02060a842d885a280472d1c01185d1004a1be464d40258012078c1288235136d008e00485d306562a4c3958c9a802b2bfc00a401d82060fda005ca9304b60072001c0090dc200240028003193a00a464c40039932099c0018c99001600242b586870e320f440c485d108e211bc45086328017326c00580070049002e549800903da0072001c003000e1adc007400384ce327c22b80090ad6134c3518679000a184c34381ed004620ac0058609004e327c2ee8c9b00063252013c00f0e820a1464a402592aa003a00ecaff003a3252001c00500120f9c1f583e507be010c35b80028047148c1a085ec8007327c1fd8c5d0012276c0f68367021221e45fe834100462d1c64f84570d120014101846509061ddc001839e8047327c0048005036a158402e86be802707b40b8400b801218b400280d713d9002664c800b001e2d140188c990016003c0098023114a327c62e8009168a00140128c950a1a0d9c1bd8be1112a283450c802f081222f43b7828d044a00ec5b785ee804b00f464e4023800a3254023800b001e00241ed8b45004621a401f4023992a011c0118025000a00b401340478016003c5138c9c804b002c0078b450012327c01185ad000a289464e83dd004900ee4ba8b9d036a04a2012c2bb0c61008e005803b000a011c0078c99192a1434004802500960f6c3c7836700d22d1444a864906a2282401186cb04861154055837b08120eb4094868908ae0b14124824d036a089450688bd005e07142a6801318ba0e2c33084e50f8a0e3c3188b750bdd008e005800f19323254023850d000a00245f08a33004a012c1ed878f06ce01a45a288950c920d44344803b08ae10241d682c5049209341bd812900e2283445e81c50a9a099c19880230cee0e2c1a0869d093a093c0b5403b992a00ea023cc9f192a00ea011c869004500ee00280090016003c5128c9d07ba2d1415d88950c6210244e981788073090c04140098012325464c80258016003c0238be1168a0a040b684788013004c005800f168a001464a8be119320d9c01c8c5d144a286464e876f001201a448788950a9a05b431886490fd2009410f8225036a0b0c5b784e4807300e40028c95009610f464c80690396002c4c4800e8073014464a804b0a9a014c0028c950076012c64c80690d12115c01c4053800a325401d804b005a326403483670a9a26640de80550fd90146005800f168a1f02025c00b001e2d143e08c9c808f002c0078b450f82327201ec00b0942003a01dc00b001e2f845198c95144a32742a6800b001e3264034836717c200ec434803c8077327c01d8047117a22dc07540478016068c007403d8fbe1eb44198a2f0c9210b201dc00b001e004c64f88a504ce32645f08c95168a0014074854503de0ee40f381eb0eae08743f481cb193a0ecc04c82fc804b326403488af0b9a0b6a009cc99144a002c0078c9b193a00cc5a28097000a009464d8c950a2a004c22982e10cd50096005800f168a327c58689dd004a30f4256820f09ee2e340c6402589aa009464e8c991936002c1308c95001e2f7c64f8b4502da03a415d80470095009600584a1001d002e64a805100760014012803d1af6002c042402580ea14745ab88f918ba0e9451281c1117a00945e588a7193a225464c806b17d21924204836703060ecc0d5878f00b604a403885a2802b1f8c00a403d992a00ec0028053005a00f464a809710d200fa02ac8690f59014e5128c9c80a3326464d803b000a2c0c5ab8051009200cc57585150026114c170892080a332745fe8b571129012e64d8c95034203bc13b8836808f039c173403b992a00ec64d835b008e21a43ef87e3137611ec000803e808f)) (q (ReplayFast.packedGroup 5 0xc00f805903da05d41ce84ff0e0e182c290819906ae23da004c001067e00145498c9f0152001c0cd869710fe057400d868d0022002c03f81d100fa000c02c81ed001200045498c9f000a1a5c19f80a9000e01f4134819b10fe057400d868d0022002c17a800300b207b40078c9b18ba070407b838b11360cb436d830f046e18b40af400982ea0e7427f87070c1614840cc8357046d001e000800f1526327c00181ed0d2e21fc0ae8007000232540048017037a09fc052400780022a4c64f869710fe057400381bd0011001e00080051526327c19f814f10fe02a434b82a5000e00843848041073a03cc0ba844a80130024000400f80520052006c0291845000e0018c9d1449002664a8367004d000e64c800319362d5c12d80090b22007464a40038006003464c8b5718ba002419f8be70092025c3ae8c2307c20d9c64a40038012003419f8c99193e02a428c80fb16ae01242c888b7117a003c64d8013005a1414240847f0005003600c8c99001a327c004802f0d2e000c1d387c6803332645f38c9f0d2e002405480190036018400685a9000611141d384570b3200c43ea8529025e04d401c400d8012003464f80a9067e001c17f847e804301341524015993213540008781002a001464e813d193e02a431e8c9500d215341b3865712d20cfc0608697138a009401085ca804b327431e8c9500d2153432b8969018227142124021843e016c03782a6802b007c3c08c9d027a327c05484cb0d2e005443f834d004a1f541d38848802b005421f8c9a802b1e0464e813d193e02a416e80150f02327409e8c9f000a1d9426580a90c7a02f4010887f193e02a409583e88043008434d85c306c2216c12f82c109b627144e8401596ae005434d825b005500865ab802100320e4413482ae80631b5c3238044805f0cfc002809a80273174009402d98ba149a003c005000d00ae41e8005800a0002014c02900123254133802b003a3262015c02916ae1642014cc95193221bc0004027992a03b40ad40258166327431e85b8804700245f3856d117a22dc0f28c950b7a007645d81dd002f0cfc0c040139846004c3bc4015985a309413486b518ba0322009cc5d09d5004603b80730549002e03d800a801f096c496400b81020a92003c263128100160b08c9880072c0c42440018006001c62e8001193a32542a6800500120f7c64c835f044a01a41b389bf1396002c0078b47173a07b431e84370b92005c00a84790d2e2dc4162887f0ed1002e003800300ea2d5c0084007800e003c64d80090002327464c863d000a0f7c2e48c950a9a10dc25180c506e21f3c21d835f0766005c0f6836d04b6) (q (ReplayFast.packedGroup 2 0x1664a8c99000a001c01140059932000400781ed002e00142de40078002001c0018009001e09a467e801719310026002800719363174001800d0dca2392003c0010006003c3ba8c98800b3264004800500c63252002c001000a21fc54980070336327c34b833f015201f4008807f02ba006c346800b03a2) (ReplayFast.packedGroup 1 0x1c002800100060cfc12d8009125a2d5c2c84009800203ec4d84007800a000400787031929))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408088008002400000060006000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408088008002400000060006000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408088008002400000060006000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 158, 173, 174, 202, 205, 219, 231, 235, 243, 250] 0x408088008002400000060006000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
