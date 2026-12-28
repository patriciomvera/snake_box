import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd159b244)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b837) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x120890)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb956b236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe618c29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5563234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdbdb035e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc3d802fe)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd2d9e33a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xcb58f240)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1d239434865)) (.fork (leaf 0x1762ac4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11b806)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd65a5348)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac738e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcf597242)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc05792f0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xdcdb2362)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5b8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc357f23c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x102a03) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xca58d240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd95ab248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2dc5789f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6565234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac728e3)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e879) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xce595242)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbf57723a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdc5b1360)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5582f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123896)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be36c6b8d3)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x121812)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdb5af24a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124898)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63cc758e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122894)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x16224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd1d9c244)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb5d64234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45a839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d88a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdc5b124a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc4581300)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x123816)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12589a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x124818)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122814)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc0d7a2f2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc357f2fc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd259d338)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de3ac678cb)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb6d66234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd5da4346)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xced96242)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x73066)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbfd782ee)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb4d62234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x121892)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdbdb024a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8d6a236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd0d9a244)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e80c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12681c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175a175ca2305d50bee46d84fb05910bde2ae851885eb22e4451832485e70afc43342f194da10ac13d42ef93222cf44c742ed9d160f2c74642eb8eba219a174c7c316461f02173c88715050b9677181631dc90b8e56f832a857f20ac15f42db94922982165c0d1029d0b262e88b070ba50b1e061814e858b29544798994858706540f242a591460a9215fc829027d05ce0b98a6c857b027c06e814e85771fbc3f88a828573168c58385a0856b02ac0a742a5916222e453982d306490a8e4378b2f10d10a863f08b230fbd096e12d8a72853f20bc2b48518853b09c4135813c8533053c132874f0fcd0206040853114e50a5e5368107084606da14ac86701ea21b2149ca270d610a4608383b4851f29b430c8664851b1d64433428583de2b240f4427b82da29b213cc6cf04c909a63f18b1f0fcd099e4f78b3113d509963f987ed029d098e3ca89b10fbd098616b8a2310cd096643b825884bf0cfc192825d85ba0b7c09e425b8486210c12cc87b029d095630c88fb0bfd092623a84770d6909164088815027d090e539883f021a210a120c2d505a204f211dc275037d08de16d82d9027908ce15c82bf028108be7828f14837706ec6ae422d8376356a115c1bb1ab108a60dd8d56844f06ec6aa4181830231c2112c18118dd088e0c08c6c84430604635421f830231a20c1c18318c508660c18c608427060c62f4201830631720ffc18318b506260c48c4683fb062462241fb8312310a0f0c1891881077e0c48c3e83b3002c61b41d583622f920e9c1b117c507460d88be0839b06c45ef41c983162f0a0d2c1a51765071e0d28bb0835706ac5d241b383562e8a0c2cb95036606145c341c583662e0a02bca6700ad070e53b8a2303831d7449541bf866e0c920dec5ed0bde2a0a0ddcd510002354a0dcc6bd0d7e1b04361814f1012202c54141b782d229b20d6c8fd11fe04fa0cccbbb177a06362978a6e831330ec0ab8c3c8307315c62c810b8c3e29b4085862314ed04b66398c75025a29aa0c0cc6502ba319a0b3cc29184e2ac45ff40cd819a304a005c00b1846304c0ba800b035e06c4611816717aa2f945fb800b0362062c6118167184a302c6068bff17e62f8c0db8bd282eb2fa45568bea82cf304c5e58aa31799002e0dc818103622f9c0d78bd9035a2f240d28bb9033205d40c18189031a059c0058f131e222d22005c00b16ad059e0b38b64831b06345b7418983122df20c1c183171905d60ba8b9c833306645d54181836206bc0c581a503562fec5fe8beb17ca2f545eb8bcd178a2ecc5d281bb030a06045c28b8717022dd40378b7283772e542dd8b90837306c40d7818b181e30445ff81b517ee2f945eb81b797862eec54f8bbc836b2ffc5f48aa917d506ce0d98b7102a22dca0d9c18116e906c65ed815b17b906be0c581ad178d062e0d781b1031606140c08b9717322e445c28b8717022dd40368b72836306ac5d341af834a2ed20d6c1ad035606645d441ad834a2eda0d5cb9f00062e820d2cbad02aa2eba0ccc17503162e6a0bac18302ea2e2a0c1c18903062dea0c4c18d03122db20c6c18d03323c447878b468333002c5aa418d82ce2d8a0c5c175030a2e220bac18302ea2de20c1c18903062daa0c4c18903163c3c7868b448317002c5a9418982ce2d820c2c17503022dda0bac18302ea2da20c1c183030a3c347858b42830b002c5a8418382ce2d7a0c0c17516ce06040c18f091e0e2cfa0c1c00b169906060b38b5a82eb05d40c08f0b1e122d020c0c00b169d05d65ae816794ce2d62005ca63169500260048af1001505960048aef0015058e0048aed001505860048aeb0015057e0048ae10015001e0048acd001500160028a93000d05760028a91000d056e0028a8f000d000e0028a8d000d00060008a8b0005055e0008a89000505560008a87000505460008a850005053e5348a6514fd05065338a6314f904fe5328a6914f504f65318a6714f104be51d800a824f28dc00541179392002a08ac773000d044e3b8800682231dbc003410f8eda001a086c76b000d04263b4800681ef1d9c00340f58eca001a074c763000d039e3b0800681cb18dc00340e38c6a001a070c633000d037e318800681bb18bc00340db8c5a001a06cc62b000d03463148006819f189c00340cb8c4a001a064c5fd0005031e2fd8002818b17e400140c38ab2001a055c557000d027e2aa8006813b154c003409b8aa2001a04cc54f000d025e2a68006812b152c00340938a92001a048c547000d023e28a8002811b1444003408b8a1e001a044c50b000d021e2838006810b141400340838a06001a03fc501000d01f627f800680f71364001407589ae000a039c4d5000501c6269800280df1344001406d899e000a035c007099a0012033c00709960012032c00709920012031c007098e0012030c007098a001202fc0070986001202ec0030982000202dc003097e0002024c003097a0002023c00309760002022c00309720002021c003096e0002020c009096a002a01fc4b1001100de1168000805f08a4000402b844e0022014c10f0009009e0748000804b039c000402381ca0002010c0990009007e0398000803b01c4000401b80da000200cc05f0009005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12dc6a541c5845207142718d3a838b12dc6a441b38366088c0538c51042506ce0968c7a83330664110820103c2313a0ccc12d18f105b60e6816d0332071c0d981c5097116c63048a6e8b5f23c4302851089031af436086c30d7e11fc3a8814f09e21f8c22f8480876321e443a83b104b10d1619d83448b1f0cec53989fd068905960b28a4114b90f5e46b888f065103ae0ab836b01de03aa1e5c93912760f5c1e542db82ae04c408180ea8013002416d44b382aa0bda14fc155053d0c1e0ca830684ab055c12a448f884e00241a9848f096504660f38ac103d503ce0ae83c901fa05dc07981188b0319a4536457f8cde29b21dac3b514ed157634a8a6e8ab71a4c53745598d3229ba2abc0070e5115563358a6c8aa719b453642f985f229ca2a8c0010e6105860b089ca8a9f24d453b454d925e29da2a5c163147d15264958a768a8f24cc53b44af82ca12ba2a2c15b0ab514ce4228a728a5f21045394231800208c228fc84314e5144e00185128a3b057c46e451982ae03aa180c30114e5145e0ae863880ef055403b451582a200b20b7c16f14d90ede1db8a76877f0efc53b43bd877a29da1ddc3bb14ed10e60b0843882d705ac5364069800601a20acc15914d514460ab85fe8a13059452e41fb801229820e8c69114dd06ae0aa851882eb0024259403d807a29aa053c1fb014e30c461385e71851029e28481d1182605d40e88c130a12029c0d58c0517da07340b68199038e06cc25c81c516fe2a5c5c0417597fe300c0ba81aa814f2fa40538bea8747383c1d18e1082a7054c535428784fe0a1c09e40b5817202d409e437186e204f2248c009092212ca287c9b30a1b264c592898a897312e45c941d183a2306a255c4ab1db1142e2558ed68a13074460e419983322efa0b6c16d179d141e0bf868114d914165398745116620fa281ca6f0d821a521a2ca73068a1d1442345019d6a26d475b42c19b820b046e144ff99f61b1467e44eb9c1e21f470844e39a6e1c6c69a44db9a1233ec67e8aca89b337043fa8dc289af0c8c553832c89ab041c1de44d384ba1162268c7e704d21d7c1dd448784ca121c0a7417182e229b2267c9fb13ee2a0a266c32915aa0c8a265c87910ea2a0a264c331069e0cb2263c54305251316215812107ed130e0fb81e6898306740cd813c86af0d541ab84bf8a86174225eca6d0c3a0eba25dc08701161f021dcc30d10fa29ca0ecc6470c9204fa0e9c3b914ed07260a884da836b190c31e813e83630acc1538322835f1dec4cf87ca831729bc34c8b0b0d29062653789ff0307181434841818c2a1afc35940cd903a206409f400b897612f40c08183034a31540c481d30392002c0c581af036230dc6138c3917d206d40668beb1852160c5de40cd97862f5c0668beb185216bc5e640cd97ca2f4c5f18bf91816033460f41c983922fcc0ec8167180d074e0ec816703a6302c610800b187112f60968c7e8977320c64841fd825a31f20d2c1fd0976074461081a503a6303225dcc3503a2306c6098c3318522acc61341d1834a302460381b5035706145f741a5830a07245fa418583a212ec25e81a5035612e40c244bd83322f0225dc16d17a112e65c784fd172112de6a180071a8900166be80051afd12d66c5877f1b1912c672188d71c8912b675589a31d5912ae76a83e91da512a677a81651ded075677e80091dfd074e0e48bf903aa05b40d78bd48393074c2548199039112a60b68bd2894f35bc3af8d70893f03f40bb8170892f29b40bd804b04f505b65e58545179905a63c388a309c21f0a014ca6d02d200a40b6448d829e056c0a0448b93fe27ba243c73f0f95120e36086bf04c912063ff8a8288ff1f7c3f484f108be053c3fc8a8288bf1fdc22f447993262c9c4c644778a4e1a6a234c69714dd117e3fe814e888f044c0848916888b15742af813e887f1dec21dc99f132110a6147813e884b29bc5008692883f3a2c1e68e8c883329b433480cf011a053a20bc3fb0da20aea209c83d14e5033e53683af019e19a21fdc6d50db209921faca6d0e2a185c1d743f3931a2c4c4ca43ed91d223ac09f43eb94da032c06d866687d3284453740938baa024c1f3c5e1029d0f9605d8355064d0f8e3c68793027d0f1e1e383c9028102a605480ad02790f861c1838102790f761fe84051501024e2ea80930ba10f6e41f8a7287b3118c1b6845887af17d42fb8a82879724fc49d8939127a053c2f885f315050ece74589411d190ec633c8a82875f199453643ad842a0eae08e828487530efc55c83b8874f158c44c43a58d961b1c54143a3911622140a743a1956e05ba1cfc943128e2a0a1cec8f711ea04fa1ccc7830f850e5e6578cc2872b232c44c43938a6e1ad21c8caf70bb50e3e4388b0310d50e364238a7287131d744df82a0870f21c4582886e870b29b40b98ab904f50d8e4978b1f12650d8630c892a86b7200c1ad435f9d7e0584760435d958e079a161c20d05850d6e2f288dc85e71d7451182f28697053c39f884686930c9c56e8322867b378c6fb43339c9e057c72843219376265a18dcedf06350c7e12c886a863b2094416832285cb0b94774431b85ca3b9a18cc93114ed0c3e18785d6862b039c07487c0861f2bd42ec430b8e8a29ca183c30314dd0c1653b88f3144a185449543038d7e1ae217fc7d90faa1f1217ec58b0b22)) (q (ReplayFast.packedGroup 6 0x381c70e407980f201da20cc06300be021420c4765842a1d8e09b81e48ec3014c057425384a608c23a6c08700fa174a39ac0b1067e0c9413b827309811cc63a7887102221fa2397c265029e1d3c3f4472d86760c92395c7410f8d1ca63ae89b10fd10ee61dc81408e4f3ad421a8eb687870f0c5404725810a022c2e9472383ee0eb234bc1950db62c1434b47218eaa1cec47485508e3f1b040a7471d8132174a38bc6c10a891c4e10b8a808e230a0c13e84c08e130ca456b83248e0b1c0458e84f313761f92381c7c5162e1f1a380c4f313761f8a1c4c4fb07110ad62a1886d052a0ad42eb46ad8d5a1bd636086b48d3309940a78741035d0c7e34c86b5163a1afc18f46f18d8214ec35a46eb91a21baa377c001027d1bae2a184fb0ba11ba627287c50d26022c57d85a88dcf1d0440287c68dcb14840d546e381620cec19446e1922a037c48e46dd83ca2afc0f544df89be072236dc6110d7e1ada36bc0e501b21ada36ac5db16061752369c99f0d9f1d14366c7c301121f2a1a5ca7304b60964295834a8d9713942f085a88d8f09640a7873f0a651abe4cf88df0d191ab614a86b50d7e053a355c5df0a72175a354c40309891a9e5398745141e0f6a20ac41507ed1a8e2f082bc8d3719142618a6a8d3321b434c86b483eb07d410381ea8d331afc12c46978c220c1a34ac61d0a8628c43584693811602242d2469183a2026c234468f8bbe149c2d3468d874219b20d0c1a1034606da282ca73141e1412345c6150d6d07c60ca81f08d0f269c342c99b132917d613286cb0be91a0e29b85df0bb91a0627081c886c70d8c53b46798fbe1f8c074841886d70dac1b4813c8ce3040c28c409f8c8226ec4c54095812a027c2eb43038c2a0c0a337c14f04ca1d443f4466d923a246c3a08607029d19ae48d810f122919a6303855a8ccf238c472813e8ccb1cec2a8466394e614ac2ae80c30a3d198629b86c10d722c4435a41f1816207c21d0c93d127e053a1b8ca6d074209ea1b7c36f06e1197e11c8230815f00c4057811f0a29197611e82308203040428c465786fe0df409e465582ee05ec0a0465386ea193e231845883e308340fb811d03e10ea61d48a76869b0d344598a728c9b0a24145813c8c9723bc478813e8beb0aec36382648bd323bc2e7c7550aa117267358e808b8b39ac73e42239cbe38ec11145c39c2a389a2e0cdeb1c0916f66f58dfe8b77371c6ed45b9800a36c22dbcd9d1b6112de6ce8db6894f12dc25345b39a023452271cd011a3512d614e8cea895b335467544ab99aa33c210fc21f198504b60968c9e8953321c64f44a5825a3262246cc8719310d6e11385e91c51089e11385cf1c2d089e11385c91c01089e11385c51bd9089e0f085c31bb907860e284e31b91071600284b51b65001600281c503c2089c6b34005800a367a0e2c35b038a1704696435b86b616f468b435b859e16ec68142cf853a16e4676429d853a16dc66b429d843e16cc662421f83fe087c65841ff825a07fc64d412d83be04b4644402d801e00340a88051053a00b20afc8ad02be0d6a166c2cf0ff62004166848c85ef20ac29081550a7e0bda102c4a5040906160c285f48333061460b8199095a30ba0efc18503be12a460c435f86be12aa25cc4b9095517b625c85ec8c7f3a2474d46399d0e3a6a31bce891d3118d67438e988c67399473b46319cca39d2317ce33045518b67058e228c57383471046299c163882313cde31bf118966de8dd08c4736fc6e846219b7e374a30fc2211b5106ee69081ba8c13348c0dd45ff99f234322feccf71a1917ee67c8d0e8bf3332c670400b801632f22fbc00b197517d660b81de830b17d40c28bf08beb2fb460241d59dda0752112ceeb03a908667768ef083fb3bac77840a7814e328a0d9c0a71941002e053800b194d06960d98c8a814f17d40fe82250432029c0d28c528beb06cc64745ef836632320eaceef03a90b9677082e489573b4425545ed9d9e12aa285cecd0a1517ae765850a86bf3aa41af44b99d4e0d7a258cea3097108b674f822c8457390411542299c7e08a2199ce3d066612c47244333866639522f4ce130b9f37f42e4cde90b8b37642e1cdc509c736bc25ac0051b3508866b68220842735ac10942019ad20802253cd6503c1001611384b5000a358c2538d72800b00146c044b5896a363a0ddcd330375073669881cc838f34bc0e344b79a560712113c5c1044e12dc69484e31a7112de25b8d468b83344c2deccff0b7733a42dcccd30b6f33042d9ccad043f325c0ffc12d1909077e6168198825b12b4096821f03fe313461581de825b04b463b44ad982a12a65f68c0082db2e040b6422f96fe05b20eac22f03aa12a477d41d583aa3c0a117c22f095a12a477c44ad83aa3c021afc35f1d7a12b4759435f86be3b1a25cc4b91d7612b475844b986be3b12116c22d1d7212b4757422d86be3b0a115c22b09623932115c3331cb108a611484b11c9508a61998e568447088c2588e4684470ccc72942218442088c2538d7a844700146c44221896a365a109c2130442129c6bc4221800a361a109c4b51b2908061008213094e35da109c0051b09080625a8d9283c3078410084a71ae908060028d8283c312d46c841bb837607842718d4083c312dc6a741cd845a07342718d3e839b12dc6a641c78456071c2718d3c838f) (q (ReplayFast.packedGroup 6 0x26fc3ef489b84e609dc09e488f944e279a446c53b10d5027e529809e911730a42f38c26910f2fa42b28bea8477127411d487d91c20e8448d4871826e219610681ec90c73a5474b83b31cf639fa42dce8b10763a3242cc8c511312156536820d10a7041c0b848518d8214dc359484392820f4c53b45f7933e26520d9c8d3118a0d22005c5010bee06cc64988471086002a0d9c1b30015211e0708c808e4f396c4808e5c8a0331242d88c4a845f140453b8eb70e4e1a6a0b6c16d09ce08ba422ce39117238da421c1a5014d1b1e3638a728ae715cc29e81aa8147028c10a85d28fb3028c09487d8908304ac41fc42107ed20f6058872c907725744ad814e906329bc360850301221ad2417c13702722632391c0a30e450e3e1c7854690370cec19748198c0e203639d8914901315cc2bb813e900f044407488688fb30144018406f94a2239c4f9403180621452036c06f00da17423ebc5d700fe17423dfc14f0cda1d0408987ca8f77289c35647b58bc2139436587ad95f6169237ac5370de91e662f185e515051d1e53987470a5a0f6a1c6cafd07191e563058afb0cd11e2e0a784f101251dc653689bb09f606d433c47638bbe14dc2eb472b94de018403286070cda0394234471d88460fda259c53d09651a6e4dd8a6c8cd329bc35f86688c1729bc35f860708d1163e3ae8936888f13c427b814f027e181422344358a6229b408387e70fd213f421a81b68aff1be437d82ba82cb26840b2453f847a102a298c9bb09f61f7a23ec7c502121f0a233c4e70a2a04a4535445b94da014c5368431020e04d40db4433827e06d4305858e884b1bf40f4811d14d503760e880dd0ab9102e1288230876313c41c94089811602242d043938a860b221c7c0f70a910d3622d8458868707dc09581e8866b0994395814e863f09940a787410f95096e512868a84af11d422c4255841a1d8a04bc8670e6221c404b814e849f289c0fac54310cd07ae13b82730f4106f673f8e908353102c0ccc467095d061629b86b882cf0994241839281b706140b3819880ef01dc0fb8a6a80ef02c403b831f023229b40f386450e1226ec0f583290352083c06d41a994da234c27d86790a720bea0aac1f714d503fe745895d1d190386654817f1955036e05880770e120ca40de88d3144e0f1405880db0f0e046453689bb0d361eec3d6811881b7036c0588a6d023207dc53540db93761cbc040c7f30e0901de19d8a7300ee280453740798a7e04fa03bc7ad14de1efc058825b063e07ac10881e7069a0cec38e8a6d0d3607d45398343066a09544d98a7708fa0f0c2198795077e042c08280ff0352094412782570f6601e43cc8a6d14e605542c7815109ea04f42bf807701c2036c04042558f7e02c412d831f06761c74536869b14e614c44798a2313e629245208255019e16043cc867d07621d741c7407980060504535812900f204f2040c081084905560aa813d025229aa2c7c1ad0ee10d3619f834d067629cc3da86d304b2163a377ca6d0c26151c071855284ab288c536833b14e613bc27a87990c26154c07180e101b624dc21282550eb21e2a298c0b1067e0cec1a6871d14da1a6c53987d714ee11f405881eb0422079c19d871d14da1a6c0fa8a7306860cd427784f50f321ed41e18a6b025204943ca810b0352154c07080db084a14c42928077035a04f428886ee8faf033c3cc86d288fb11f423a86ac8f2b29dc0e98ad307791c7610685d314d5096e19d8a7304b62804537425b8f7e0cec1a680b1063e1e5408c81eb14da083c34d89bb11a213ec3f18679019e1fcc29c871d04b51f367368e7e8f7329bc53987b90a5610923dfc33b14e61efc5008a6e8f7f1efc3e647d183fa08923e6c33f067629cc1a686d28f8332a433f8caa8f7f02c418f8795023229bc5368799144e1b6a3deccd119b11eee53686110d6e03842a947b391fa1eca3dcc0c30136147a3dbc6b501a21ac23dac8e70e8a267c37047b38e7215423a6c43514d90c7e05881bd0e120cec539831f0e9a29bc50081950d5a289a3a6ca6f144e02c4384833f069a0cec5398a010d5a1c4426b88d306aa150c392886d0d6a1d3435e87c51342266c2658a490012257c4f9431f816206f4384833b14e60c7c0ca8a6f14021ab4513431f81621c2419d8a73063e280453747ad83ee29aa3d3c28304fa04f218fc0b10e1229bc3cb8798837b0c7c0de8ac70fe602c43828a6d0ba629aa0dec31f0fe606f43828a6c8f4306440c9813c8417082c0f443b58fc62c743f241bd863e06f418f87f3089623443d089b114ee10d41da41bd94de289c35680b1140227ec4fb8a730dc6234c3d389a7136e06f410a85d314d51ea627887e28ba707dc08e81e8837b13c42a181bd0ba51e9e3f984f10fc50ed627884c70fce042c3af83b48f431fcc27887e28f3f32a433b8caa8f37357c3a48d6088fb288c23e8a76878b14ec43680c30d690c7e18f8a270d5a29bc4ff43c3878a0f0a3ccc33b069a0d2a3cbca270a86131c06886b48d5b27b459e89ea863f0c7c0ca8a2714de234c2a186ac863f06545138a6f0dc629cc2a1831e8ed31af43b4479583ee29aa3c8c607127e244a345c6bf0d1506be3a281ae8f17149409f478783ee29aa3bac511027d1dce06f84688ee304fc30085108edf0fb421f476d829e09643b5c74f10e51da63618a828ecf) (ReplayFast.packedGroup 6 0x27604e883710660fe247cc8f910860502400cdc11002370a476c84311d91bae38a86ea94773a441d946c780c6019c36348ed91f223b243bc6fd0e3607b21c6ca7310ee0e32148c74d13620a4251cc139058528de20c8704946729dc2188290945720b44f34a2994da083409b829694431b0c35948bd9a4e1bf469240a7917a029c50f8c9c814f029c65b4a1f995232ac64a8ac519251d363a689b114ed286e2b586808eeb192c3ba472d892a0b4c3964a1992262ccc48a4a178eaa13dc09f424d849a08c2148ca7708ea0a4248bc9171632246a50aca6d024206da2bac5710aea04fa0bec17d02f22a02509c523035528464338b2910d1225644a877f0649283664184a914d632cc65a80e119261232505c0b103ee0d761ae81e8897b09b425e4a0981ba053a35bca250d161c7c35b43af94da06d41d7437b94da13ec1bd4a078e1a15842eb4a058e36083435a4a0394a6076438685610dd927de414828c85cf220417349f194ee18744d985488e871c1c2f185da871b1d0c1c644bd866e0cb21bdca6d0e2a12f21bcc37906f6266a4f6c8d1072517fe503854a8bf717fc2fd8cfb19fa33cc5658ce4939327fc48a49c794de27fc34840998b4a02642d149c39826221c06d46338f121fc44d384f7076908ae04580850bb108061158632838f071c10048bd814e32e2319c8bd0c650d6e45e8e7286670ccc70a8e2c8443088c3cd816d0a020d6a109c2130f3608846d549b98426369a45fc2131b490cce19988be845338c4114499b817a266a3a6c9c30e991bf637e8a6e92ff01844bf49b587da26e2393c0151369016e02d87269153158445446ef8dde29da331c66314dd14fe13e82d10a7d241e45889c88c63204c31841c1838229da457c061115d227e099889e8f2b1e5453747b386d214fa212c6f3084908fe3c187b2847308e411f899f0f951cd656487348e431e0c39041f1893207c22f4c8290bd1135653b847509a909fe13f89c6916b1e2445a4031809e00c2135c37d04d5107e7458e8d083e241a338c37b0ce1147e28f8a7283530d1c0d444a98bde12a24f2c71b0e1a0a1214fc5230a820a7a4efc71b041e1ac24edc745133e1f0a4ebc0bb0e11273e1bc837b027927360f983dc939314b44e449cb89ca1f224e4c745141e21224e3c379081527167178228938313ec1d74135826a26f60298514937304fc0da861712f926d632b840a935b29b4385867893571c6c10a8a6d137606d427c86789353204c50087ba933b204c513886c92cf204c4b3499b817e04f24c9c47d029d25fe1d08607122d25f63028510916b13d445a496d94ee24f43a9854c871f0e3c0a741c391e626c40e1496b8e361b724b3c1ad0c61194e0ca82568c632804478437386e60dd409e462f8c9e194c1b9813c89bb13740e4432f86aa0cba059c0b3016e04f2050c62f0c6100c6050811f006125961d98a7692c307fc10f839701c2324a189c31309d629ca4afce1912a722fc7158332929b254c74643139c1e0c4c708486390c612c24a5ca1d0f3125266e08adb1b85170e2e18222928f2a0420e817d04f5251627d87e291fb29b409b88fc9287232c4a0c8a11131098e3ae8262926b1ad458686b28dcb150437241c193620702499c13f05b315a429082d892630494094813c925f339427f8cef1a0924b605e864c893f127c536492b93fe2472494c9a91372132a491c7d70f6e0ad2490c5410525209e4118827027d0b664138541035509ae16c823904d6102a26dcd0b09b63394677490f94ee23841d08546921b02dc28a4909827a02a428a4907879e2a02163c7b70d6a0b1c4354905809a0502481c8bd1ce123f621581b691f70f9c2ec43bd94ee108c1de48f987a2250453b4671826619c2478ca2713e523be38686b091db20ec001814091bb28044f948db8eb2154246cc9ff13e5235e536816f153205c2332c7810cc9233e4cf87be8eb71d643ad83be901b04fc325880c81e329bc07881d113fd233626c8dca908b0cec16b870887f31f2c3668111029d0d0e24e80b10685063e1fc8414830f32a46558187031e05021f3c5df07cd17562ea8b010bb1074e085861d03a51d1e2b285a68b0f0904396458589ca161c2c28717029d1c9e32586648a5f22b445b8a82897329cc5008746871b29cc1c6852e834b140464a8a6d14d6320c07081a5193a32ca117c22f097118be422862e84471c9c4228222845b08bc1164333908a0cca2f7c5010bdd129e3cd84a6800b14043cd816d000a36da100c79b0401084e3cd82128c3f1e6c30f48c78a020692096c16d0a0204b2053c501014d0716280879b02da07122dcc16d0a021e6c2dc44b58a0205b425a42cf8a0205b416741e182da14043cd81e11bb512960b685010949087e280816d043d07fe280816d03fd077e280816d03bd036e280816d01b50a76280816d053a33c22fcc00b0bf117b611785ec86bf08bc1af44b1845e12c2319c7270c6518c6393863084532114114422b908a38d411548bf8e4e398245ec7271cc5142645b85089177159c2b581ac820b041428c48a98de622a2098c131026a04f20f7c1ed155e07ba453ca73027e229c39c83da916b157c3218680916726644ce8a82915f018c277809291571b040c548a98e1e1904376451f8a5e2c5c28f48a7903e208409f489f8846040c0db42cd9b820b346e1489d89f6)))) (q (q (ReplayFast.packedGroup 6 0x1d4407b854e966f1b7459ac6fd0e8d2cce49881e68203046c080480186b63a0a3fdcdc11b8620043fd489d8eae227258ac4f10ba92ba657485a29387270c0ef872317fd2b2e6418a6b14da32540708b14919b233456544c38162130a598cdb51655012630b804881ef044c07b47d985061f62291c52303592cb60d681b50a1923e668e81cc8f173a2c47c8e8c87231e2c1f38390931f32cc5614573931e2cd44c545258a4a15ca595cdcb15952c5624683968e0722c4381499593222c544ca46018ef61802592c615127e181c35f851696470e5c66d4b21872e12b22edc5370bb51f463e88b1f845a2c6e285831a885329b40da8428962f372c5658dee87b727f41ed4b0f995232ac0c3815b0ced2c264fe89f2838f34640e344b597fe304c44584b49607237c2fb438f8dde0e3a57ec8df087d1c0e132870295f313943e2460191be18044d88b150bed18064d8843e8b773a2c5538e8c8a0b186c4be41c98aea04fc27b81c882b315742ad86fd02b10fee3a2899f0b750d16300860f14d104060cb810084f30fec13c433f84ba0c8a04ec33f133e283c28283450a4a29ec04e491f8e8a267c50789148b77181c48f45b78b6e16ea57bc73911b52bc643d851e95df0d2428f4aed87c60422331c663029d2b6646885430bad2ac653b8a2515612b4e5698ad895d7185c288476581761d92209c7450825223643d888c8ee3234c53681b509f61c5417d83f50a6e0f8c3b84ad995b21e2a574c0870b4d060e5078182883329b420c8700959b2b3453b4ae5917222841924ae38c7a185c4194a138a82284a39ec8b911420c9a2e7c73d0b9d1a9e29686a695c322c43a287c28f370d7c285879a95bb267c3bd899683f723540fd4adb8d56053a56cc06300ce0d8a3c5c7630f152b560ad865495a7018403283628a47148c25943db8e8a0f6a568c6fd03d921f603080650c0e21f233fc73d07b503de07b87e48cef19dc33f814e8bb7019c03283e70bb62bdc3b148af87ce22bc2778acf9606176a26ec4ed03b2137409f436394ee0e842a783630ea218540a74acd94620702381c70309ca121a4a1c78f1285229e37d86f91505139e45888a682a716a42738152869b13dc2ea420788da0d320f9c1f3040e07b22dcc5b90b752aee38f86b894cb1e143218a6480ff01fc2d04ab194ee2aec09f41598b62056254fc4ed027d2a765588a768fcb1f9457b87e8947707cc10481ec92c313dc34047fb8ff6053a45ec1f3041207a2105c1f3041517ae3ae85ea910f1b0435f87690ff2053a3cdc2e506361f422f5c8d10a8628c4508450194ee39e473f8a3a844f17ac18d4223997e221c4b04221953a221c65f822082db2a744438cbf117a088c3cd816d0a02089c71345bb953a16ea002ccbf110e22f40024627953a189a19eca9d067904b6443812c8b73221c65f85b8896b221c65f84b4859f221c65f82ce894b221c252421f910e32fc10f40db910e036a1cbccbf072d0a7665f8887053917e665f85f8801732fc0058ccb19c50b9654f82e486372a7c18d4acb953a377a562ccbf19912b0e65f8cc695832a746f043218c82267c52988e70ef60c82353c8b10d4d2afe46884f10e5d2aee1ce861b0a912ae613283b48213234427b87de8113022412c814f021214ca55bca771462237c20bc75d0a9d09e620b8279057516b62b083e70b592aae1928aab06592ad61aa80bb06452ace53b8613127e299a38fc6bf0e3d00b601a802c81df03bc28c4ab1946227c205cc03501712ab64688530955302d419141e194b215bc37641c5997e2a7444381c50b7625240f04aa791f2056c41d4007800e2a022cfc59f0f852a9630289c88a1f23cc28744df89d2137a551c4ad09c7138c0e34aa1933e239c4c640f991ce17da076c0f901da14624a4c9491b592a7e76d8a351db92a766ea8a9d1baa205c6eb4a9d94e60b5c6eb44db99ea136a54cca6f0fda1fcc13282bd8a4e0af42d5477394a623cc4f742cb80c201ac0658a6f0de607442348527059516ae2d38af30b5512ee0728772811712ec0458b250f91048e322812314d90af60e882bd0ab904060778100952f011427c8a8c8b67240c74144a78b66129a0d4c1f903512a562de85c29527083c05d86dc952321ac5968868951f04fc4138550951b0f8c1da4a8b85c20c8a544c8a311720cb20ffc8871826222c0ff41df910e077a543c4fb11a21faa542c8bf1b7129fe53988b10a5a104a53ec33b014a0ca253dc7830f1204fa53cc99f1239077e44581de8547234c2a182a294eb0cb4557832a94e3195c16d4a698c8e1442533c3191642151a34ac7150d29299627c856d0d01298e0e38d051a31113e22b844f03cd24de30e89369413140c504402185f200841804a6194e614b453041c7917a071a110c8bd0441129e45e84a6839b22f40e64609917a18220ddc8bd0375071645e81c48b7322f42dc41e1917a0782530ca7314020f6a4a1c563128522662b188a31131297e3d2855094bb23cc4d8899494b71d7c3f44a57912e03041924a55841a079205cc0b9009e1452526ca3503811bae05d85650dd512be23084ae94971c5430e85370d61291630b85ae9487245c33580e5029d0f0608383c0947f13f427a81b6947b014c23348379402204c4f5405d8ac21bcc376404980ba012453684fb075d20ce475897c8f7b342426d84ff0f79) (q (ReplayFast.packedGroup 6 0x27fc4f540f581ea04443f04889933e0fca1b0c8f713660d82441c88311122a0a5cec73b11b52da60588b689737228c3da4b99937e2a1a5cbcb33038d0e1e4628386972b1d7c32e4b619c36254a146c8c905192d4e27e87de91db27fc32589f2900b042c4be45019cf239bc73f85011d2e2d4a25dc6910976053a401c805100606e2054c0a90dba067447643ab83ee0eaa4dec13113791c4e536811d0e251ef666c8cf50f7923b60fb88ec968f1dfc3c2834885d31d244cf82e89667077c2f78c9d131e336c14e8b4714dd272e19d832e8dff1c343cb448791622cca06fc915123a037c24346c98fe6272a2d6c06309ca16b2271c2cf09c517d61ac835102f9155e37f85570d9217d22dbcd990b6d14d60858170835714d40d5409b92020d9c5b04091813602445024187830e29aa1d3c8a3104a0e9a37bc99b0f4229520b2c6f713f20592206c75d11a21f7a0ccc40d03312e4e51285370d752e4653789ff0ab52e3e10787a10db92e3620388408d57234c1aa86aa900b1da440281b889230d4c23984908cb31c6c32c4b05867a18a215ac7d705691c4e0be81708daf039458286d6841308243894b8b94020d2a5c4c137171104ce099813d00a60a5a5c4c49d07ed0f361e783cd1501087623d821d091d086e10d82968a670d2c12c8532826704ec0994659821619640db4a33855a28ca4a6c94d1d152aa638684be8feb0d545544133826604f215bc05506aa1fd415b4b1191ce23c220bcccf19b2105c53741cd9a0a07322cfc8b10b3d0c662a78b1106312b0e45f8ac28eeb18343018774970f267c3bd8994970b13942f085a480db1c340364b838a861ad22bcc7790af12ca637e85a494ff2ca453f4b819b9a189a285c9e30a1512d625a8b7e8bb715942ed4b7f894e13fc53745d38162174a532c0bb0849221e24c8735098516de6d684d90b6d1fde3fb888694c30d5405d87111515295e45884e105d124be0ce819b0982226c11840cd94ca0332380ccd9125d19f63bd8702813f1904529809f0de622ec1a0443b94f610ea2b5c24114ad132e12c867d099513ce13e856a843322c453041d584320752046ca6d0e0213cc046486b90da2c7443541e18de607820acc6c502b12db65b68a6e96fb1c2c33a4b7b8aca1bf42d54b798982130a5bbc13f0c0a11a21c4c8d107112dd65078af089c7138c27f4af18a562bc2487c4e5121d22be03088ae8af3232c38686610cdd0e562bc83948cdf099433784f104d108a670c822896e7266c161432f814a0cba5b8c9b91b712dbe70d822896db14b437980dc8ceb184435f867496d7099439784f307692c1658286b8966714a443d8848811b02342aa4667827e199c3028914882f12ac5a3422594ee288c20b41fd83fa08922a5c9570a9519d635c8b050db519ce49781c6839319cc33a8a8280db150c468806d0391223658e888c963714ac29d854495ff09b419740af815e097a2e7c8e90b9d28de51b8a6c958b036c2464ac39b722b066e688e4952f37ec2de4a7185a6295e19b8aaa949b0b7416f899b16650d7e2e1822d9cde39fc74b84b106be07f41168224945f24841d74865823a2192509c4fb0e2a27b22e2ce6f1cfe3a5c258835f04320754116cb1b045a3a4474982ed1cce17124d5cd9912c108fe3aa823e83f728bc0fd4961896e1364595431b9d220c6a299caff0a65159e2b38a1291db24c414248a19d1623b4746406f944e01ba33bcca90cee32aa2b5c2dd081513762b5804309b91df6023804313550b8e45082e28c3f066c0098a70868b23dc1a246098efa157c4b042138c12084a0ddc1bb04250b960dd861e84330b9410c41fd85ca07f2313cac10c4d25fe5608df491cb2b046f940a7814e2b120e6cd1f0399227e65a8ac28113022453943db87b629ca2e7c8110b9d20760218a968d8f01ac363447588ea2932393c4a314ad1a9e032897e8a7f0044393405b808e016a292c3650242100c38e42038dfa080a1bac81d0a4904061ba81008a0b239428244b38a4212ca045c6a714e5021e043808a86d30da429f481f913e29b211fc81f047d015e27e8056805b04a40164b6985a60cec38448ef8a8623ba125c24b046102e613b80b88307060c5374acd94ee186c56640b9823e02e25b3c2df16cd0d0638586ec85c70d04171873c96cf09741b9810096cb37ec70148af80c622ba5b1c2d3037d2d864cf874512292d7e30d84c695db1d745764a678a8629dc51887630bae1f5c1d08a670a9e18543a983e696bb01d409f4b5b8a721512567c6190b5d024e1f38acf01252d6624c819b0e22097426b4b57872e12aa1f2c26d07c92d5610781950db92d3e16984bc874f29443c288c9074d2d3624c8b4e8f3712c4116879a87c70f8c5a64b5389620c6a5a8c71f0d652d3e0ca8a9293e329dc518875911ea27c25a6c75d15592d2e30c897c969328c42a187150c3a1ac20d2c1a5158528365068ac28d431a843764b4789fe3412331c24301ba198a5a2ca6d192a03840e249a1866e0caa284ca4113421bec2844b4387ce11142d447718a7a1dc23e8ce6d096239fc1af8e9105ca1f42024ca6d0e2a01222fbc71505f5142e47385f686370d7c11682e50a16086418d81d496830474536402d816e00b259fc73f0fda1f221d7c13f00e60eba59dc6610d16053a580cb0103012ce650284248ea31e642d540f794ee) (ReplayFast.packedGroup 6 0x109423b89d9025d058e74e809105021dfc0b18e9d00e2108c09b80910efe0a0413a8147012a042c03982bf0c1a150c59784fd036e2814278871f11a21f944b18869165e04341518af307f1058e46887e6812b3a74048828100e60afc0ab892d0c9a0a2c144877f105606b459785431d3a04dc0ab849d021e059406381a31d3a04dc0ab849d02c625d438681e50dee067404a86b282c71c340b141a385261bdc529805c82cb3a7409b8157093a29a4288897b02c71bdc35984830fc9051e74e809105021dfc55640958d1227ba048c82b00e620a404889b514dd02464098a73105a209474e849d107a01cc15f882b105201c45978091012a29cc74e837902ae266c12684231712268c2a18137035a12744698317028e0574306810f14d614943ba8603131225ec0ec8163029605fc32a81ed0532068a0b1c27b10aa13f435987df053224120a3c8d31d3a108c05d8543018204dc0b18e9d08460de45c4849d14de051c302416387ce175c2ec84fd145219643598a6f09e21c7a04aca7514d6150c0ab899b1d3a0de40608137084606b404a8e9d093a14942118b89134604dc0d6860d0eea180c087898912f607640b1814b02fe07b40d186bf14dd058e09b842304f6215427e86b301ca24643a4827f11a21f7a04ac095117209340b1860514dd058e32a815b1d3a108c5c4849d14de051c0d3409590aa058c74e833711720de42118b89134602ec060813711a20c142ef8095068617620b1ca05073d02464098a73105a209474e849d00e220ac03982bf10522cbc11d8349064a0ce445c833101222cbc10a8543140a1c6c106879711a6267c3bd83b1063e030c43440919d3a127419288b911a604dc0d683bd1d3a127419288b911a604dc21181ad156a0d643bd80911d3a04dc21181ad093a25ec4db84ed14d61dd40b186f314dd058e0b28163021620cc537416391ae06dc389817f09fa058c3f382bb04ca17c42ab44ed9d3a25d44bd81e914de29ac21185b5100a235a048c7df0fd213f43f98385145206dc085809103d229bc2418a6b0d6616d429d89870eea1cba1dec5430212076450385df0bc21dd434c439f8a6a1aca1a1c71b09fa09ea182c2650ef62be434c42ff84ca1f920d3c7b5029d068e3598517034e068c49f895d07790a66032806101ca290c48c83e90e920082126c2350499051e4d181471d3906e657987c6828f29ac29287411391042674e842303d21bf4084852514d5042653785431d3a267c4ff86050a12246c335846909761394084883313121f140dc87190e490426085869d036e13f41c94091835a294c0ec8adc80e7209474e849d00e2204c539882b165e20b44148091017608ec084883d15562ad41a488b911a6051c5368215026e3a740a38a6d08460e7c270878903d229bc37e807309fa1f9c15083050fe625d44b88963053229bc74e85b514d50a6646b8855053101ce53784e10f1201cc74e842314de25c44b189bb0f8a0bfc51481b70fe6120c14c40738fbe01cc27680990e5e0d0a281c5270a0516d6211814b07ee0ddc245429982161acc29d829914d614944ff872a873f13843c48a5303b20c74473899f05fe265a1a1c9ff0c150c763c481d914350c1674e84830d7a1b0c1da8963134e26dc29787c4828f13e44dd82a0825f3a744ba89710915042674e82810f1204244bd860881233a74048877f050204244bd86088123209474e849d00e2204c5398b2f105a20a40978e9d012225ec304412f94ea0c7445c83370f120e7c3c48a731d3a127441e84e106f222d453684231712268c3e18749026e0114222827f1336040c1a188b514da040c74e8137084613843c481510e3604bc0b886811302261c535814706090d0e1a184fd147e05bc0e58671028e29aa1a1c99b1d3a0de445a8a6d08462e244d184e10f1201142228151093a1a045d08981130e29ac1a1820d0f2d0e7e084897b0c110d0e5368103026e108c0b88147060b29bc30f848a825f1c3409742a3900e04343e3412f94da04dc27e849d0e3616d440f899b03d20bd459440918d5602444698829008a3a7424e84450a8601c4415898912de26040da8075021229ac53683570bb20a8c2928719060a045409783e712a21e644fc850914dd0c162f085df073e29ba048c8d3054629ac0388e9d084220a4022881314e620b4412849d107a1114597812b060a1e2434088b509be13f45368a290a4a239c4cf899713a623ec4148045088a150c597882d0e36043c2eb87b701220f9c086834291f728fc0858a6f0f2a21440a781150cd91aae3c98108873f27fc3364343925629ba182c49d04760de45c6407b93622bb2038c8251d3a29dc4798a9d14da2af40228829105625e44098a73165e20b4355896f0c9225ec03a807b00e2153c1828a6b173e2bb424e8281156a150c1a184bd11a62e8a1a1c5430e860a0424e8ba10e320d0c54488ad116e234c1cf88fa86870d0c23e83e71686169457d8a6e97470a8c2ec811507cd2e860498357151211f25cfce9d093a011438d821515da0a041ab8a75097a22e423e80928d57182455e410f8e360834149409189c2042c24e8137008a0a04215844509be1a0427e8a3f0cb202440878113022a1f241518a8881230f9c0a786ab01222a242d44abd94ee23cc56682be92f33a743c48979156105ae32c8abd02d523de08581b68223))) (q (ReplayFast.packedGroup 6 0x1dcc52985cf0cb229ba2e7c5cf14de1bcc17b8a03106720a4418ca531621207e3798a02902b019c03186ae90230b640ec81e0900b1c342a187b68fc7185453b893f11be15323eeca6d0206092e21881b6846b08d412547a98f5229da3e7ce0f0612384232dc4fd0216196c47e47738ee629ba395c8d10e5114a6294872a8f97042c0b8431d94f60c723e4c91d161624623b9c0bf017a1f241bc83e114ee27fc51187728f93294c05e80bf0cb2195c3008a768f5f220c70847a993662aca3c6c14f0eeb0f9c27885dc8ec3270453647478a4e16aa396c6490c11058e536817b02c51cae2ef887b16b51c9627089da8e2714b43a340d181960342380c71b0e1a174a31fcb190f8903460688468843718fc24b413b94da04ec027821a8923234455444278422109c24846f7902621145394513832a1a521fcc71f04b22c6c0a740ad91ea0fe2019c0ad0066144a0b8ca6d02e22a6c0b9428d8a8628c414646eb8bd629ca18cc31914ed1b7e0ca8a6f199e1c0232cc8e70cb11b5e1d1800301d11aae465877911311a7638d870b03d10e1e12c874f101e0e1a346c6f104c91a1638f8a6e8cbf339427f8aa28c97192c32cc9ff07ad187e53783ed15ba062c305c9a7136e1da2301c275171117c658c87c8887b0a1c26242698fe609a21f4c3e9087a27ba2e8c7f30f51173e1f489fd04ae0b4c53945c594ee26c411245b58e36150c2e845af91e626c44c545ad83ca16b2131c26d04c516b638d89ec8b4f288c4f345a592a62a5c70d45858a7621ec5138813111a26722b3ca270acd160e3c685ce8acf204c4738b088aaf042c08386b08a970b4c4e5453594da108c42941b983721f2a299c1210e39088e1118a6a861f158c464830e8a371bf437981e681bf1b3406f409d813a29ca271c4e314dd04ce0998a6c8a2f14cc539421f843e2cca289c0111379144610f8b9689bb01842d643fb95be2932037c82500dd01ee50783fa808f011c26e4043808601ea10dc21b14d914264718b9c8a07036436b450195922982279caf114e5086610c8a7289db2dd453944978b8a140220cc70d00b90fe64088af6832f0dfc0cb810487af27bc59789e8877b0a0c3b043b993f614220fdc71903f50e961be84f2873f20542b3436f91720f5a074c0e91c1d0d860ca81f28687125413a8a708663269434241538b4e1bf40a9431d91ce22220d5c51b03550c5e47089ff0d1907d651881f482bb05741d1415f90fe23040af42e994de1efc30289c68547294c454424d8c9a1cb20d1c36f0d51059657d8b90825f1fcc289410f81922d72084c33906620f0a04cc7af04ca1eac04c40e99c220c4c1dc40c787ce053c29c85d881830d8453b4095826e12741bc871c80db20ac414806d14da22d44da8a6e80e30254537406d80da20ac038885d017603043a780c702ae285c2ea80e707cd031e74e80710eba29dc211806d105220b4415881314e62094597885d10c229ac1bc877b0dd6030405d812b133e239c426875f125a04bc4cd80e9049a08c43a48109021e011403980c7139229ba087c7490ef6267c09f8a1709c20e4c2ea87430f8e0ba438c85e50fe222dc15d83a513ea152a084c74f07220f9c38d85d909fa1f6c3ee8abf15aa09ea073ca6f012b27fc3ca406d94d601c4430885d104a204c539882b165e20b44148e9d00da1bf40b2812b047602540da8a6d1d3a261c4c0896f14de12744ff848b0f2a069c0738765033a066c0d1830481cf3a744b7898901ce06d45368e9d093a261c4c0848b147227fc284897b12de26240ab80c90d621acc087871903ca200c0ce864d05ea042448787c481cf04fc222807509c2175407383e68347193417a409580da1bf4038831702ca3a74416881314e6209411d806d14d61bf4038886110ba20ac5978829012a1d743a78a771d3a12743bd8a6f11ce267c4ff8795034e0c140a7826505ea0204144828b14da2e3c3b284c1091625d40d187e305462a7a0d1ca6f1d3a1ad441882930e3e120c5b5810b08321f8c10a842303450c5e53789ff034e1e5442e874f0c12053c15f82a307610c5609f8a7b088a138423e83e70b49069e2818a6e834713f450a416580da1bf44158829140501b60b2806d00e23a74412832114da20ac41481d911ce294c56e87cf0fb61d3c416881314e608ec4268861063a0afc03981a30dbe0a8a0d1ca531d3a1dec4cf81a3042a12742128a6e83471bb453781890b0a069a036c82b105205940ec899f034601143c4806c834720ac41481d91d3a20b44098a73104a08ec038886110ba01cc0d142a394de27fc2d786050d3a11a214cca6f0de61bb42c18188834f162c3e241a3940e280c2cc8595062a0f9a0b2ce9d14d604ac24e807110c220ac41481e906ba1c6c149816500e2218474e8a6b165e217424e812b03d208541ae871b0d6a1d3c53783b10e3d05965368617116a04fa0b1c04d04f5051e5368215092d03a613a823b13360de432f40e781ce03a43e3412f925a02f405f899b06de197204ac49d012901ce41588290eea0afa038c07114da01cc15f8a6f15c502561408ab4812326ec55c407194de3a740488073057e055c496849d165e025430680c50a8601c42418265140a1094293855880e33a740388423026e02443bf8281028e02540858073057e150c0628157125a127459781630d8228140db84fd076a) (q (ReplayFast.packedGroup 6 0x234424840a593621c3418183450a7a171c2e5813f0eae1f7a018c0a50062161c375405d809e069420b8acb03be2ffc0078a6d14d602ac02e8a6e815702941aa83bd0982005424c81b680bb013c0d284171596077c5ff81c714da29ac02e870d0002204202ec3bd0981013e00881950d2a29da012c9bf06f500760ef848c80230044535812909820044535801d0ef6009408e8a6c804b000409189bb09f604741fa844511a229b427d87150d0619e200ec011004a320c4638a6b033a24c409481d7023a071c6498a0d193a00744c781df17fe0354536879f14de2b24388825d074a152c197874914e626ec02480cd114a145a008c01114dd00de2a188d10bb9009e083824a803b320c4638a6b038e270c0d28c930f822222008c0111592077c5ff80271906231c53580a5003a1bf437983ad13ca324c64e88d1006d007600881df17fe29ac00e87150e0229b200ec01103be2ffc0138c83118e29ac02780110ef629ac4e18027003a1cb40f08a591146191c4138394803b23442a1819501be007428085d10e5e1afc18387b70196035a00ec1df032a037c468854314d6270c396856117fe12cc02e8a47149e02ac4688a6b00021d5400e84c0815704fc055874f016618343c640b3832a1ae418387750e3d02ae2a1819510de219c4e8812701561a94062846881571ae418386bd023e035423f405d91a229ac4e181df17fe01740ec80010eaa0074260404f9926327446880370ac229b427d85430bba164c02787ed0e9e1dec543404f8bc20f9c38f83eb0ab100de0e3898f141629b401b8a6d0fb22de406a8049116a000449940378ef61e7c27d89450fbe099424181670a6e177c29388570a890076433811f13a20b2c1834011941a071c20b8acb19060074649848d072e29ac537870b004e004401b8a0d038e105c565870b016500de0278641016a1dfc01b877f0c821c2c6548cab0cf6054414184fb0ec215cc3b78a47149e15c429e88d1128a14c44d685dd0fda120c15d875f01562c3c12481cf03a500de2608001006e09f402487610aea15cc5238a4f11a213ec3858ca9195619ec4a289ad0fda120c15d8537161e09242ee81d30156073a05ac1c714de32a46558507001e03d424c80b50f821e7c0ed82d305c229cc0ee83550341077619388b90696283a0edc7f50341073e1e88a1d0bfd03d6320870b05ba150c5648aab1172073c379805d0ac202ec3478a47149e2ad4191867711a613ec3a785dd01ea252c43441cf89ae0d540d0404f838e013c0e781db05ba125419183550341073e02784951952003c0e384c1016a068441f8051029a14520d0c70b09f62344150874f0eaa19dc0d085750d05068631d83f4801f003c00b84c081af2744234404f85120a2c260401d941a071c0ed81a1141a071c20b8acb01ae068450681c7082e2b2c38580b303ba066c53786f314d6013c537819b003a1dfc326809e809f0d2419182a514e60974296804f0062119c15c40d78e1602cc0ee819b033a29bc1498a6f0de6073c0cd870b04ba0b4c170804f14e6035c458852d0d2e13742f386c707f10a4e191877b0c9a027a0dbc7a7077a0cfa0d0c195004e234c50684171596071c320870b0ac229bc02e8a47149e0d542a18b7d09f617741f3874f01ea1f8443487f91295047e01882830efe0bfa013c1a1004e1304537811f0002076425986470c920afa0d0c1c71376069206fc0df14dd047e5378a530831037e0d389d10de903561aa8b58816719040f08a6e804f009c02789bb14d9009e4dd81a5004d02a61328af9063d009e0e385430e1a1d340d081cf036e042c149401194d62404013844d08a20df4006801114da069408f8417038e2b2c06d81df18262ffc02780310efe02a4059864d0f4e23443008b8714ee03542a1899f0ac21c342ee85e10b2e164c2cd859d08fa1a140c540d58e9a267c27885cd0b8e1f543ed81b90e8a1d045398a7d01aa06dc21a8a6f02162aea059c37d002206940e384171596036c60981df17fe29ac52c8a6d00620fbc3bf81511202267c4c6864714b2209c35540a994d629b4018800d113500461be851314ee0d9c32f80110152071c506877b01b6304c0ef8bff016629bc571815105b2209c390813e8167009c00880b308a2113406f86e30615197e2898a7706ee24043bd865e8c7f1d0449e87c88b3f1b243f984e50c7d0df62cf837d070213021bec4c106fa29dc300459f838e06740d286570a2629da0e3cd110dbe071a06fca6f08a2113439a86e301be29cc29386c1133e167c0c540df94de114422689010e6a1b8c19488b914e6267c50780de911b203c4a04889993a263a32fc99f1376265220bca6f199e105c0ca865e815311340138a6b1a22071c36f8a0d01b6077c6098bff01aa02a2441c19510c91d2e741822c8e6f1d2c39b8a8e90bb33cc684485392a2255c54147e99b5a136459844bf8e2a12fa3b0c9bb0ec10c261f383088ee726cc49b466f87420c622bdc8df0742053c3a08a7881f703ec0bb817089231dec337426989e209a2184c6f30e8d0a6608981b8800f383c7088309000e220a125c24b14d9078e2bd8a2703c602ec248870d0ee62b6427b88ef14a620ac41482bf021e0a623b9c70d0a86234449145cf810a1fa20f1c1e314ee23845138a530b9e191c32482bf11b229ba2e7ca53083229ba0f1c1db03c6) (ReplayFast.packedGroup 6 0x222206dc0db108e04b203cc8d100f20bca332c6390c8118ee2f6863a8cbf36b426c8624849f1d5412741d583aa3a5431b46298c521d9c329c0a1138a18d42d986418bda3a5431dc1fd0c6f12c411343339c320cca1adc35b0c6d18b61ad8e848c4f240c31b46239c12387a2fece070c59002e00585fc8bf7002c2fd45ed9d9217b2113cec9044d137645c84a311220ca21b8c94714d90bc61788a7282e705c40b9427b86e209ea0e4c87503910f6e57984dc804f009c536429d87b629ca138c3950539088e1ca82228067018c138400d801a00ca022c793008918862518894872b077c1ca440186ca108c20040f7857603dc0a7460393762a1a01bc70d0ac200da096c12d131d0aa6154865c8c031b843df45ff9062191c32482be8bf32c9c3f045cf9b32173a2f9c5d10e5d15ce46887e68a57295c0df870289db1fcc13c85730a4e062a178c87b0a5613b417888170169166e518859b0d19140e3038503122517be3aa87ea84f705bc13d810b0e361ac22f4ca1d144105ce46b81730e9a2d4a2f2c26d134100de27885e1006d178e0cd80ea8ae70e842b982648803100430145dd9b3236b426c8ac28b9f36843f4429789fa13ec14b44e38f461eac3e443098ac20194184441187ea138c20845cd9b5a13642dc404b80960e122dacdad16e216d200bc499002d0d0632083408b97368c6da88cc8b8f1c7c0b545b589b22b0203dc50300f5075e4d2899903ad148621183770241116653b89b1156d0216236845880fb021403e44bb907619b221dc9170cd612ea090c12103a50d9e290843a802f0d9c00b45a996ae12aa2cec8a30169145e17b85168b3728c4345459794a61962184c0670611145e379870d14a6158428b81d90dd9164e0ab87a68a9f29dc3ae89b10a9e03640e044778e3e11da2c3c0d10d22053a262c2810989005e16984630ca5005600b8015113615aa2bcc749048e06e2183c14f11020c1a23bc477029d151653988130a890c7e0d6831e80df27fc03745759c1e0c4470844139b42104a0d1c2810345104e1f584128a530b6429445738c0e245a2b8ca73048e118c17c42cb80c2019403582ca8a0f1ddc2834559904a0df22aac81313e5152e169833715fd12a62548e6c88d711c42358a808a8b2e2c539406982f60134034453d865e33443de4529827e209c3ac86648a3b1264256451790521d54468824e8a2b04dc38e45138eae20a40fac8d103e90df6451837c80fb01f43e345098e361c340f24363834e0d8a1dbcad1034d086e1ad8e830435079e53b83b715ce0eea0aac15503cd07462ae81d10d4616aa1e0c4230781141e39d85e887b722c41ed416b8d6a24d40b586b28a033a2c4ac8e8c83a7101c0e943f79702138c1fb44e79906077a209cac10826138e4a48db489bb29bc539852d14021394331444d89c2113226bc28108562e22265c71b0e1e079200cca6d026e215400c8a2883bf077c4c7889f143e007223fc54308fd12b605d821503c912ae5378a6309fd061e2538187164112a64a986d71c3112865368055042a00a2248cc1311161292246c2bf0b4d0e5e5908847072d072643c81c9099512163a4853e88ff2344508447b803a2c82228c7f70e3d11362738a7281b7036c4c7889f143e2b1220bc41714e510b66418394882f1d145078a7f011503d62fc80f4825b0d1409644139b9e2392208cdcf12fd0fde6e7862687eb37344bf404f9372013a1f5c9b91b750f4645f804e814f029c66e4399814e337a005c0a70015088e11184aa872f088c25643958446336a0efc1df09510e1e0ef85ee81b7036c254409d86760272147c28f14ed0d1e39b813e843f087c2714307915a0c1a178c2f114e506de0db8a6c84e301ac1c3411b904a1bda023c2150b6900ce1388032808b011402340eb823603aa150c53b054101761a3805c815b1e0c0564043808a010a1c7c781104614221bec77910b10dee41586e481eb17ec07a41bb8b62272207dc1f701f503d607a81ba869726ec21f434581b617ba19fc3770a650cbe67284ff10b90c9e3608528863f0afc447430b8b860d6c3a5410393622c0a075c10301d50b3e1678b7e860f1fbc2f9851c80ff01f403f416b94da1c6c085816a851f29b414786190aa6020c1c740978576025a181c49916d103be08580ee85ff22e4449832882eb11ec0ba4025804a29b2148c2910d350bc65078412859727fc4708317029e2c6435342bb8b9e1f7a150c52b0d8221ec2a241bf848a121a009c013001a09040df4293892a0ddc22c428b885a05d2144c749047a2a92124caa514f5078638f852f0f69077638a8617098d076e3a4825283af24e40b041d384ea12541fb41cf91a6232c53a41b780aa0bc20d0c7ad0b5105762f186f90e25049e0fe84a103a9047e5138b8281f704ac1ae40f58f7a23e2071ca6d023a03ea06fc99f0e760e6206bc7830a11035607180d90aa903362f288c30bb1032e3378a76816b22e438440b381f629b2055c15d01d102963d78e0e80bb07e42428411095d013e3108623129236e2007c00f1826036c506841714262b2a018c53f04a629dc46f8a9c80231d745cc400f801e1e3c02781a514de071c0088a7700ba003c38681e11362065432480a50af1003e02e804f034a105c56581df17fe071c386800f14da004453b8a6b14de2b24018877f13621cb40ca8661014a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c3eb809311a601f42748a890e76164c09f44c5850213241ee84c48a971e6c73681bc8a630e8c40580a48a570e041c183ef13360a92285c3810706266c24141bd94ee39e41d981bc83570afc0d543919d163a34280894d01fe256c03b839083eb1dec4d8850b03e910de2de80699c06188c5b7806887ff0ffc21b452581be04fa289c2dd05be04c428e409791a60d5404b450397fe304c1108396849f2344414824e89871c6c2ed407991a201e411285370abe13dc2ef85d8844b29dc51288f30ef626c4468875d044a153c2a18acd04ca1fac27b84f1057e053c08a8872825f178409744b18bc22c5203cca7711e6144c5668078825f13c40974491900a08c2247ca7b05dd120e140849d06910ab62518a51055911fe365814e886f0ce425740698b663a545b087d0807300e403443d386aa1792014ce0f1c221f3c0748311005210dc1b843c5814e17ea0e4c1c90b010efe14083bd81760d541a443ab8176152a164c8c110d907165ff8c13038908865ff84908437088410d429f829e031c29c856512d60b2208cce6d023217241d98e9083e31e3c462829f03e206b21c5ce6d0c5a0c0c2f681fd10c6089a1bac49914e1071644581c486bf39bc316811907660d6c320434592be0a3219dc95f051a200473382f10cc906c61d1885b03610a36736862d06060cec31d4127938a08044af8801051a18e417685ed1cce049c31b833b9d2a0ecc1e941d586b6075218dca6d13761dc42fb4119823229da181c6270c720ecc73d41199cf60462163c06700be289c15f853b078a2c7416342f38bbe16aa178c2ed12c90b8613a8b628553379c1548def09b22caa156ce250ca50aae31c8496855337ec2fe8e030c46194a146c9c504020d6c40085ed1d2a18dc09340a3944e20da006c00d0cb2145c051820d14d6128c2e940a3801a26a4051800d0cb1028e53980a3001a128c52880b1108a1eec4ff40a3801a26a4051404b82f6012a051c0a314a2209435540a394e6028c00689ff0cb2128c41e882d0f75012e10a804a84bf127429240a38146003432c425d85ee22d40d6424d944e0afc4f340a38a2e29ac25180a30ba61c6c3cb8a270de2150c5028a4111a21dfc118860b0762057c38f423191a217ca0bac353092605d2104c209091d077e51381de845b07ac52a41f18ada22320efca51104a279a0d8c95f100219920d7c82514a223cc2d3416782b6292c42886550f95046631c822c821b16cc74a84b10c56257c0508e6d06b639fc18d40af90a20e8204dc2f303bd00ce74e84b0801b00342f58a6b03e2145c535811d0232003408680330a2e29cc18188df133e29ac391811d03ee150c51880af02ce2b2404d871b0ba5026e2a188c90135043653982d314d607c428b8a6b023a043408c41678afa20240aac9e50c361ac208cc49909850436535800d169200cc518854314e60cec28b819d1592047453980b10e220ef45bc881b021a0dcc154410d8a2e06745648a7308c604740588711077a2de440d8373047a08d411882ab0042195413d40af90460a3204dc7d71462150c3308b3b07421d4c3e4810d152101ee38382e680ef1c1c38c8a82807b1da449a403b850e1aa2006c06f0a2e1264058800d023207dc535400d893229dc019803b001a1dec0ca8711033a066c1818a73016210c44cf8a0f0e8a0bc403b82e1151606c405a82ad0da61f0c0d78699007a1f4c3038787121211fc04d89e5074a28d4281838b077d01de28b849900661dec0ce819b016229ac0fb83bd13ca097433b400d8e22066c0588499001a097a01dc11d14d500ce3bd88d100661ca428b849914d6174c0f8871b0b3500ce0198825006600ec35540338a2e29ac3918c13068a04740708e7b00661dec26c8d991b5a37ec6888e25093202c42e984c303e2333c38d819b033a339405384ff0bf6217417288f90c4a2a145c08c83001e173c1fa85fd00ee02bc3b389c50402059c64a8ac51642129c2db8df11c06257c40086391026093203bca6b0a2e1dec24c811d0986174c38d815500f601dc1698416849b389473d8a7714e6379c12685bd1d3a0d7a0b3c77b11a2059a0aac49914e60b4c22a80768077294401d40d981b21aca01dc517093605541ba81550076145c058849b0ef6204c22b845500ee29ac0fb89e486eb130c535407b8066145c05882c30e8a267c5078a770ef6240404d807b0c0a14aa0aac11d14d500ee01d815514e6145c058849b00760b4c3bd8a6b03ee279422a89e300ed055624d8517016205520b3c53109f626ec34b885f02ce0ed2057c5431c1e3844427884d110a281438f848309e215ca01dc11d14d500ce33d803b101e00cc4a1403b8cde126405740338a2e126c535811d098602c424d8a6b0a2e19ec33780af006623441d585770a2e04740fb89e5075606740cd8375101e126c441803b0a86225c44d852d008e1f5c49184fd0e3e242435c800113a204fc062855a815f145c53581f7023a221c05884c305be27940cd889b015e13f44f641fb936e07ea33dc67b00dd15de468857709ee011a33dca730a2e126405882d30e6a04640fb8a6a8cef195c03b466f8a2e1c8c53543f589b20fd2254c98112f615221e9ce7b14ee3a5474b8e8b1d1a03fc73f83d30951061e6f38a7312be2d847078e11062616f418681870b6d07562f681d483eb1d740fa42f3908e) (ReplayFast.packedGroup 6 0x7b2122cd9914de34445368bff070e325404d849904521d94609888b085a19cc6d080471b5a0e6419788f9150a173c20884d90bf60b943128b8119ca399c4ff88e706660e9c2b388f11c4a379c03680a11bde0d6c4e28dfb14da1d94468877b026e08fc13287291cf6333c64a822109fe344470181871cda18b41818de714da1d944458c950442304c27f8d1109b236b46cc8bff199e061c24b8a6b01c2320c0b6423f834e1bf428d84c303dd08a60238a6d14de033474e823f1bce06fc5378228819b289c35f849905ee150c08f87070e321acc502860d048a18cc304855f09ee04e428e81ed019a1bf426780d0848b093c09f41bf808e13646d68d111b322ffc1c38a6d192a026c1cc85fb05ca1894537832f11f22a145c085dd066613fc672888b00862344304855f09ee39ec09c8a6b1906147410380e1096a37ec60985d50ce616dc66785e10b9e06fa114ca270ef627fc4cf88e7154203e44f98687136e0afc06484c710a2150c114423f8ef629bc29688b10c6208fc47f824509c22cfc5a1424594de18c44098522845317a4383852f0151086e302852717210826539852d0451081e5368bff070e325404d8ccf19b107666678b56837f0e8c10d404b823a012a081c77b020506963a28a0f0c0a181c0df814e82df1d14473899f049222c45078745133e1b4c0b784870c0102b63a28a0f116214b44cf88df015a18fc50c87910c0a2d0c27284e1037e1aba023c0470acd049609283fa810f1d1450788b10a5a267c043816f122a1b84302825914f621244ed84e10489021e27280870341024e24a8a8107ba0822023c093008e06940de8a72831f125409581f3031d06f653782a314d6125409581f31526267c4738427116a0a0416982f7074e13240f0818f040e29dc3d489b30c7e0a4c1c183810a56142c4cd88d30996146c0de82ab03b20c5a155ca230a4e14e44fb818983121112149c12b084e0a041698495010a0f7420a8a8104130ce40fc84ae840f0ddc420808507b9063e095842705020b4c24a83d906da063c2368a8103f20ffa0f0c495025607cc21382d304aa02f405f83e1010a13120ecc4e509de037c21441bd8f6a2b6a0d2c3a7008e0a0453982d3092a13240238495012629b453982d314de109c0d2854b0831069612a8871017a02fc1f084d7010a2734535408588ba02120cbc5650ac20952052c4e50dd21a4c2f8409394de024c0ee82f7144e22d415f88ec81270e9c5358a6f14da29cc1698047092a0a0455a82f711ce289c4ff89f31052024c09b84c9147601e409b828105a612541bb883f07fa1014235829308ba0824540409383b2106203ac77b14b9011e473899f08f229ac2b98a6f008e024c5368139074e0bdc10681ef0dfa29cc03a8a77093228e42b289ff11ce267c0528a6d027208340f781f9093228ec51c80bf017a29cc169810106e618bc1038b730f4e11cc32e84c9055e0dc2052c2cb0c7e0f9c2d585270af61ed405287830f121e7433340a594ee267c52e40938c7a0bdc18e4075802e126416988e7133e04e451c820d086202f405f857d03de05d432b82f7074e095c18e846108ba2154535806385a605f40a184c9032e1e9a023c573093229bc4ff88e71a223a746f38d9917fe0e1c67284ff00de23c40058e25105220ac17281b514da32545358c83034a04e4070801d073214f428e8b2311f212d433983d11b42104c19e89ab066637bc1ad89c50402011c53b8e79076618d403180470ae629cc169849914de27fc47388f1105220ac0da8a6d027214742c080bf017a0dcc03a877f0f1225dc53d8ab102ae1d7c32e899a80eb150c5138a770aca379c6cc8d1117fe0e1c4ff88e711e220a441581b5034a0e6429e88f914d629b40708c951906007459186730826339425a8da1135637bc1ad84ff00160b941e8833d066601bc71289c504020ee474e80f906621d344d7807509fa043c0b5896d0bd21af40f040759cf215942a180e11a2238946f38d990e8602946fd8e0312be200415585c30b7a333c0e240639cce16cc74a879b037a39b42748ccf0389011e2b98a7305a6126453789ff11ce23c4414882b036a29b409c851d0b0215942a18a6b0772267c2bb80470afa39ec40a82bf14f621f419883e700ea03e42ea8743124e26bc46085e91505011e537806f1c4a29cc6f38d990ae634445ff838713fe239c4788829105606d40d283990a7a23e45358a6d01c23254641801d164619cc2098ce50272147425a8da1135637bc1ad89c509fe002c17283d1067a0b4c4cf8e9d017a15dc733857d057e01d453d8a6f13fe239c47882bf09c229b428e8543144e33941dc899f00c61c6c50280470f2e024c36a86c311aa1b9c3cc406394da10c428e85431116304c53789ff11ce23c4415882900de389427f84990772267c6888d9917fe07bc0b1849f0dfa333c03880e9034e2d1418a85c1115a0434280894d10b601dc0314581836a29b409c8a6f133e167428d850900e2131c06483148afb055c552899b0e920e922bbc36901d6266a2b9ca6f0a2d152e3248647057e239c4ff88f089d317042d2435b96ca188a199cdfb0bf90a7653b83b31cf216cc74a862b12be02841ad854a80fb01f4536422994e6204c14e421b9bde380c3118229040216f4199821a82df22c447488eb027e29ec392407d82f601340b7406380c2)) (q (ReplayFast.packedGroup 6 0x27844f189d514de0064015811d024629b4060801714ee26cc03140c1823a29b445a8a7304321ce417b8432805729bc023849b13aa2784127801100322774060801714ee00ac1698a5510ca02fc05e86fd01a211d4317402b94da22d44d9861300561522060c01100c229bc023849b049e278c53982190e7203041018864818329b445a82f70865018e30980d50ddd00ae17b87590865006603280610c0e267c521829e802329ac008824f008e29bc015849b13aa278c060801714ee030c1c480188057018c127804709362a4c0088985040a00aa061c2d30936063c1408a5109910306201812b14e6086439f88b10a5a0d8c1f3838302a616c43dc4019952629b44388255032e1bf400c805914ee1dec02b40638022093c0238a6f041229440de81e114d900ae0238a6f0412004412789e1093629b44388255032e00640158a76802329ac023824f13aa126c5378a9300c6030c537804713c6093c24d82f70022047453688b500c6275452480c1002e29dc08340c38ef623441028a6d023a2954432812f0aca1bf453b8a990e51030608e8a6d02460ee453980cd020614b445884e509de159428f82b90dba1be438d8929039100460318a6f049e011c24d8a5105ee27744f089e313aa040445a80110aca02fc05e83730206005c1698a77136603bc09f81570182266c3d38b948023093c023849b14a22a4c53789e113ba018c08088b505ee29241dc89e313aa146c52a84cb02de005c53b89b3002206d44f84011818629dc4d9878311b60bbc3d28010818704fc30c828f0a8e154c08b80c282df03341b188ae81df29dc0008759133603bc2a4410389e60e0a080c1f314da295410688650202040c09780bf017a07e411b8b730f4e0dcc317823d09921974129808508e605f4540837102e2102420e829b021610e41ea854c80c7093c023849b15262754537899f02de011c031811d13c229b4091834a82df1dec468820514da047452a820d10ca159405f80bd0dfa2a640dc87290e8229dc0e884350cae149c3af82910461018e537804702de018a083c0d7036a041a0b7c9e113c605bc1a540c38a4e14e42ae86d10db2030c1648a8282df0bdc39081b480c737ec537804713c6093c24d8a5115260bdc0b78de70412399c4458c131c4a3a746888d9917fe0e1c5368c95040e038452a820d10ca036c11080bf017a038c66783990dae03d43de85a911f2368420983d107d60fdc3b389c5053a07e4536820d086205d4031429d853a0f267018def12c2320c1674107959e04fa031c2d3020e195c0b8808500c50ede0da834a862f1ba40a741bf8f8a1f0c401873b16ed046673685c9023206fa127ca6b062e011c24d80bb0dba085453688b514de278c25981dd049e04fa19fc99f067d0e0e53982190a5a22c439f847e86c729cc458852d0aca2c1c28d83db0b410c5e537804713c612cc52483b9133e0d8c08e812314da291438a88b5136a29ec18b811e86c71dec5378047093627544ee836300e2150c18e43638dea1c6c1db433f8d9a1f144888331900611a2179c52705e50a66336814f0e820a6218ec99f04510c5e39d88030371035657a80d50a8d0c2653b8a310e8225b40b4861b0a51066619c81f90331062653b88e113fe28941b1404794de011c28b415f9162204c48386cf04b101d64ff85ff154100de513877b07720c2438680370922053c08f815f0c1501260c485aa808f29ac03a804714de0abc02442fd8b6e13a2157c2f70ef622d4556875508650a7e0b2843a809301d40238049169a1dec24c82048273017c09c420591a213ec04880810273019c14f40f98a761b0449a40cd94e622c42a2404980ea011c53780cd0e2a1dec4dd84fb009222d416386750121033603a8a6b023a147450940758932011c5378a6d019a01d407c876510e2095437e8565027204bc10282d307b228d412b41398596082400c8a7681f329b407c812f027101d60668a6d0932011c53780750eca21c412a86fd0aca040c00c8a7700b21dec02b425794ee23cc2a7420594e614b4458881307b6168a09cc77b00c2083424c8a770b5e23cc51c813914d602fc05e81ed16ce0dcc101864f146a153a101c6fd14e614b445888131402198a097c499002e29cc29688b1102629ac43286fd07b60ae204cc3e7034101663f6826507ce1d1a02bc75d13621f92015c6fd0ef6267c4d8863f07ce16ac293823080330b4c05f80bd07c229b409b820d0932108c29a8a290032095c015805708c2016410282030296050c19f8671125901d653680cd008e29bc07c877b041a1264081801714ee01d42d78a39027215940f686fd01321caa081c20d14e614b445888131402090c53583e7166e219207cc77b14da083424c89ff0206267c4738aa101f229dc4178a390e9a21540f680bf017a29ac37e865702fe13540d384bb09ca04ba12dca251602096a122c4fd018d08a64688265015206e45798741066a0f9c27885d90aca16b2112c62d0b92046418181bf9d2e1e6a066ca6d008e29bc0668a6d093208a409b8a6f044a29b424c82290eca150c02388d114de0bdc5138245026e1dec1dc89ff133e239c2b38a6b13e6379c12f85e300da08fc49681bf046202a428d850912f622b417e861e844b29dc11282938bbe0a4a155c8d107461b5c3f984f101fa0f2426842938a4e198438d850916f6) (q (ReplayFast.packedGroup 6 0x1a0426f81a309fa1abc360816a82733254536888b0a05049e070847a820710c41d282510e92049a00cc9c50402204c6f38ce5190612d42db81028023004400c8a6f025f294c20c82f70c8e192418f40a38bfa028c32984eb0ecd049e15b81b88247379c6fd82a91d163a3407f878b1086056c02d4019803229ba083c2d104fd04160d5813e820713a42e0828c8203271410088010cca128c0ea4019803204042b18018820329442ac40df835a077a00cc01100322cf432c40d78a1e18f4321848c815b289c2a18715049a0f5c31e861715d61a2435d40a39bce36842098102810f26ec27d88d10bdd006600c801113fe2b8c3dd88b5057d006600889ff0032128c1eb4019933e29b40968019041a07bc37e89ff095a29542b282f30ef6150c3ca822880fb23443bd85071446010c4d88269027e08c41d0860f0b1d016e3fd86d71656037a014c82901ad00666fd80110146379c6888d9917fe0e1c5368c9501360e642fd82e5065e23e41e8833d025a27fc1eb84a3095a222c1108c13085a19cc2098333144e27ac03684ff19ca00641788e25133e02b400889ff144e27ac6fd8d991a2229b45ff8387192a026c09683d7094612b44458221182610b43398da10146379c6728029010e12da014ca6d025a0044415882914d628ec20b80190332267c6888d9917fe0e1c64a809b073217ec172832f11f20f4419e84ad1116304c216867308260ccc2a1806d105a389403e825b05261fec5958def06b6380c4e2820100b615942bb8e79067606c470880030bc2212c2eb85d90e3613f4014407d94da150c5138e2514ee39ec218857703ca142450286f10f6e155c36287fb00fa03cc59580e901bd02b62e7877b1bde02b41ad8e031cf6271410086651002333c0c340e594ee39ec1b28423024e1dec155405b84b6146c28480b500b5037e6f787671c062714100833a815b150c096825b052608a2043ca6d09fe34445ff84a7199e0e5a02dcb5f0629016631e8ace80af267c19f8992803300640088a51104a0df42b685690c9501262dd885b00fa058c360810b0e36061200cc0110032128c32c4019803229dc024801914ee0b2c0808a6d041a04b452a81ef0aca1bf402b8d111b322ffc1c38101025e304c4458a6d01b60e642fd82e5192a088421684db11f20f44008801914ee288c1d982cb1cf227fc7338a6b015a379c19e8dfb010e01b4356405780b21dec02b404985ee22d40838829032e0afa00cc101025e037c00c8a6b05ee239c072816e8033037c535810105ee105c00c89ff024604ac4cf88e7116a012408281bc809300444ff801901be29ac091812b11ce0404097818f05ee0394140884103e6108420b86dd0906146c2658211069e04e41ee859d02a6162c237882d160e012402d873b0eb60f3c53c41bd817e09044cd8001037a09fa091c12301bd06f6144813e832f06d4567412385ee038e4738507076d037e0808a6d025a295410681ef05ee159447386fd05e627fc071812301de037a082c157020a16c4406410191ce004451389ff13d620ac414817511ce0044536812d13fe0f5c25184ad11a2150c51389ff133e1dec53580d902020c7206cc06100ca1afc06c866c825b0474535401980220064251890113fe0f5a00cc0191202038a072c9ff133e22d440c843281c727fc303891701ca01844cf829e81ab04b45918d1109561444640808b81c20762043ca6d041a389468880e101c6333c2d486d7082618a2023c323069220b4045401980320f7c1f780d5025e29ac0cb80d505ee00641f783df1202021c45a804706f229dc0838829057e06d45a540479202006406a812f07be0fbc04383f1008e120c28d84cb0272054c583858b0a0e01220cbc77b11a20814536887104aa065c04a86fd14ee0164394418f930a0f5a09cc12f027214e417d4087802204bc17b8a6b1116304c71289ff1cce34446cc8bff070e29b464a8255041a036c0708197012a08840718399010e333c53b8e79085a1b5c6f387bd01ea16a41d98a231bf623e46d0841307a20fac1fb83330ece194c03686ac81ab00641f783df07e20044480804713fe289c3dd8659105a261406a8765077e02ec536808105ea03e446740d5802227fc3dd882b0cb225d44c2882902ea063c00889ff0f7620b453680d50b3a025403c418f847e08c20bac8b51369006600882f7003222d408b416f8ef608120a9c2f701de29ac023899f13fe1b742ce871b05a20b5445789310532146c1794139933e0c1208bc9ff0f7620a44da401994da045c106801112020ee44ff87bb0cb220ac5248a6b10ca1b7437e8565034e006407780de825f2a4c5354123933e1a3c5c288cf029e29ec302866a803300645c28983119d045e008890113fe1eec414882b022e06d41a5411794d6289c4cf8a6d023a12b42a1877b11a208a4080c1390de216fc08041039b6a0aa2080c5270bbe1bc443b85aa81df267c3ce824881bf29b4535811d095a150c4cf822881ab29b4535811d144e035429385df0de21c6c2848b3503d903564cf8304819b2a541af40c38a4e177c38b40c189ca1ed406f844480c7399c53b8e7907660ab2023c9ff14e6022c29688b1123e20843028a7b089a276a008c01114a6011a015c05f00ce0af200cc99f170a1efc0a7866d12e619ac4a789550c0a0d9c3a8401194d6011c008824f13ba) (ReplayFast.packedGroup 6 0x10453983bd09fe33947128d111d3a379c6cc85650f6a0e8c4af835f0b8616f464181c4805f011c469802f1cf639e45378a6d003e01c44ff87bb105620a44cf803b0e3610940d383048077131c1c9861b124e043c247402f86760e8c3bd859e805729ac00f802b14de0bdc071402b94de27fc473899f07721964524803b0efe2b5c3dd882d105220ac015856505fe27fc2af84450c0a00bc2c685890f8a200c2ad402f80e227fc0df84e505d100ae53789ff005e00ec3dd882d00e21dfc53688e7133e01244eb8215017622e421280a500560a62024c02f1c4a379c6888d9917fe0e1c5368c9501360e642fd82e500760a0c008827d0f4214f447c83d1067a29bc6678cd90ce6104c1998da1003e27fc3dd882d00e213fc672865901c2047474e80490272167425381cb133626ac0118def06b6018c153824a807700bc6888bff14da32540708a73077a08844458c13009a035408e8011158e02cc6f38d9917fe0e1c5368c9501360e642fd82e501c2088459184db11f20f4419e8413066636846678c13003e389474e80710dae399c050888b17fe320c167803a809b29b4070802f023a29bc4ff88e7133e1eec5138543105203640268565088a1814335805114de27fc3dd882d0b3a267c02f830480a311dc38f8b38809b379c6888d9917fe0e1c5368c9501360e642fd82e514e60ef41108b2309b623e41e8833d14de19cc209833313fe007c4738011133e289c2a180d90f7620b46d08ce505ee19647128e9d009202d454480ef1bf6072c469804d07460a643b3806710a2018c063810b09fa092a026ca8911a612c2024ce67014229bc3da83a3190612d401dc9ab1bde0d6c4e283451bf6380a018c21514c900be5378040803f29ac00f8011033606741438195159200bc1b68049007629dc5a48a6c805f007c008819b033a0a1c5648a73005e0ef4509801f00222b240cd819d050e04ac536842b133e06542a18a6f006224041bb838107c214ac53b899b00a628c431f813502d609ec38f814902aa0302018c01f00222b240cd819d050e04ac536899f032a00bc53983bd0a860b4c5378031027a08d40268a3111be18fc0c083e700aa014445b88ad054a2a242b281cb11a6175411585d70106196c0eb85e900ed01460088a6f032a04ac2a18a6d0336067414382351462267c46f863f00aa139402888df00220654518819b033a0a1c4cf8a6f0a7e1d2414487c90182249405740518182141430d89890952076c3e1404d91ce014427e801f0022066c0ce828714de29cc564802f006204f41698a770a7e1d24000899f077a150c3e48289088a1d0c02688b7115a2a2446983570baa1c642cc85e10bbe1644429818b029e253c3b4404d802229bc539801f032a0b4c0cd819d050e29b4215899f006204f453b853f05121d243e48051009a09442a180c1144e2a9c0f3810b10a21acc35f869880ab060438f814f140a059a028c01f0022066c0ce828714de29cc5648195005e00c409e82d314ee14fc3a4825114da135c1fe8405025610ac4cf83bd0a86132402a84e10f12157c3e181b91512234c115805111ce138a02ac01f14e6239c008819b033a0a1c5378031027a0b4c53b853f0002267c14482f7027d014653b8a6d144e05ac13d86c102f220ec23583a8806329b426b842b0a8604ac05f8053026a0534513827a805f29bc008801f033a0b64017803106ee0f8453b8151071e26d2018c01f002206540cd819d050e00bc02a8a6f05b229cc4cf88a315c600c40a88051016e119c2924031846e04f4000803102a626d202aca6f05b2150c38a830f0cea1e1445a8ae307ce0fb41a3402f94de004400f8195033a29b4215899f005e24041bb83e114ee0c240298a31024500be539801f002229bc5368ac903360674143812b0856267c451878f087a00bc2508147042a01540db817f029a052c4868237027a08d40a0815b01322c940b788df0c7e0c5a04cc10314ed00be53680110856267c0ca8a6f0ac62e6c4648543005e28c446f863f02460604122402f8022066c0ce8287133e29bc16c8a77005e0fb41698151026605a2017ca77002206542a18a6f0ac62e6c536878f03360674143812b0856267c451802f002206542a188c914da1e3c215899f00a604b42b188a30022066c0ce828714de02fc4e88a3d0f2a11f404c412d825a048a017c237027a14fc01782390e921f24089871f144e2814359816302162a9c1dd416f8aca15bc1d641538e9205a2099c485027904b63a088070371048e53785631736150c2e3404988060d94420401f803e29bc020ca510cb1007e53782f7003e29b445a8116803f29bc2cb801f14ee238453789ff07ae288c4c386ad0a0a182415f401f94de0bdc00f88b5022d007e53789ff00220a0424e8a6b11ce0f5c4c3898514e60ef417b825f1cce03846f38bff070e333c1e28d991a220b94053888b1826036c3de88f907a20cf466c842b025a267c64a822116ae12ac6d084130082339427f80710f7604e4253882d1052258425b8def06b6012473d863f0a0a0f9c222813f02a6138400f859d0341012653789ff0f7601b41998e25055a01240018122820f2b1c22d87a080830a0412f849d08562b1c42a821d0322064c22d813302f2273c1208251020e13142648749008211bc53c83cd0781054e512842b0a8620a415f844502a2)))) (q (q (ReplayFast.packedGroup 6 0x654053832f11f22a145c08de70bba0ccc73380a109fe33945648c13142607fc4458a6d192a061c070816d1cda089200ec8e713fe1dec74e806d11e225d44c38507144e0bdc11886090a4e1b04428813f018a2e4200cca6d192a049a005ca6f0016128c32c400b801629bc4d4400b94d629bc005801d14de0044000803b158e04ac00c401d85ee038a005c001002200ec5378ac7001602ec026801d14de0004536842514ee23cc51181c11362288c47983b90a0e27fc32c8afd00821ab452480c9105613b40878a8c808326c451188f313fe0104356882d00a224fc068858e80a3267c3bd8265060a0dbc39440418a4e1dec1dc8659133e271c0c58a49122209e40dc401d807629b4005801114de000405d8ac7084a014400e8e7b00a601c200ec071002229bc005803b158e29b408e80bb084a0d740cf8051000201047128ccf17fe0e1c64a809b19b2379c68880a70f7a23e42ee84d91b5a36641e282e50c4a0cf4199804d1d3a07e445e80e113fe19644cf87bb060a20b426e8dfb06b20d44641841f003a16a46d080a31b6a399c079805a80a726c43bd823080a3069c4ff404d817629b408e835d158e10940c9819114e619340d9804d14ee26c43bd875d05760622026ca6d023a04ec29a8423139e052c5c4404993761dec1578230808f26ec3bd82308083209416c8a5101be15b41be403b94de27fc000800b0cb21eec416882b133e1dec1dc89ff0a0e289c05d854302ea29b410a842500e2069c1828231115a13743a6860b01a605aa005ca6b00160e9c71280011d3a29bc17b888b1826379c68884d91b5a36645ff838701c619645368c951492036c0708221073210b42fd84db05ca23e431285dd067a0ccc06a85cf1bde0d6c02082f1007639ec080803105f901060008de71a222ffc1c38c131116002c53782f701c629b406d8399085a136c47c85dd06b613646d68d990bf60b94312833d06660e9c71289c504023a74733838b09d200c42db403b91ce141c3bd83b905ee2344021872900fa04fc13c821a801729ac0008011001629bc0958ac700331dec1dc82f711a2196428389ff11ce29244c389750c12174409f860512fa00643f6827902ca161a00cc8d10e520ed414b8a76801700046f38d1117fe0e1c609888b142629b406d83990a7a23e42ee8a6f085a19cc2e78def06b613646d68d9919ca13fc00582e50c4a0cf41998a6b01c237ec70183a71c4a29bc0008a13192a29b4688865913fe261c3dd860900da0afc03980190a0a0394733403194d629b40708c951116304c6418d1117fe333c167402f8a6e030a014ca0114a2289c2aa400194de00042968a0f133e19a43bd815e80471d5452f8602803f23cc06b400194de00040088ac909461962000c00114de145a000c0010022008c0cd819d14e60e9c0178a128003008c53980110002066c0ce83a7005d00065358079133e29b408e801100460e9c3888a270ef6115422b84430a86066c539843100021ecc260899b00a6119c09a82a506920c9445e827b0f860d4c0848145029a1d241cd40018022008c0ca807114de007c4cf8a6d074e0bdc53984570e2204746fd80e11a222ffc1c38ccf014e0cbc47c8d991bce325404d81c70826368427f8ce50272129c4d58def06b60f1417283d1067a0ccc71289c5040213241dc877b1d3a399c0148a6d086201c44cf811d0336115c38888e70ef611540e5899b0afa058c24f8001081608d409f81410e9213840ad82650f8d00a61528349064a22f402388d306a60ce420f85bd09d2189c0348e6d1cf618b401481190076170c3838719009900ae4cf89ff00e20a62011c011005629cc0c8819300460e9c017c7a70779008e0118a12805729cc537802b06aa02ec5a38023077222d417b825d03ba1c54056813f023e292440180868057284c011ca6b14da038408e8d111b322ffc1c38c9501360e642fd82e50056007c6f38a7314de004417880411c4a008c5638191032602cc66787a70f7a0ef447c8c1304420f4444580d5067a36842098333005e29dc73c8a231bf6095c74e8d990dae1d9c08083c912bd00be1b4810680470044537801f0082389432c89ff14da038408e8d111b322ffc1c38c9501360e642fd82e51d3a379c672853d09fe1eec47c882d07a20cf40178ad704fa333c66c86731b42104c1998031117213744eb81cb133604e401184a702e226ac0bb817b1bde03a41ad89c50402320c64a81c50b820cec73c82a70fb900c6537802f00e21dfc4ff87bb105620a432c8a4914da00ac1dc80490062007c53783b9133e1964524802f0efe0104038802b13fe1eec414882b00921be40268d1114da2ffc1c38c9501360e6429e88f91b32379c6678cd90ce6104c6d084ff01c23394641801d1642129c4d58def06b617ec17283d1067a0ccc71289c504023a740e28dfb09d20332026c3a30a622be2024c99f034e015c27284e1029e04fc3a08605066206e2023cccf14de13fc6cc8c83038900be537804114e60ef403c8a6f002201045398a6d005e27fc3dd882d016a072c544811d00561ecc4cd82b30fb900be6888a6d17fe0e1c64a809b073214f447c8d991bce29bc00f804114e60ef44458221182610b433984131b4213fc0708ce5199e2c8425389ab1bde0d6c2fd82e507a20cf41998e25138a08040388e9d1bf6380c0178a6f003e) (q (ReplayFast.packedGroup 6 0x13a402a8195047e053c3b58115133e19b201dc9ff05ee20cc40f400780e212642a188d1144e204c2c18327000e1db201bca6f14da29cc50080031026002424c88d10b060e3403883e707f2001e1d884b10e36001a005c4e7192a1294216800b14d900d66d68bff070e304c44584e7073210b426d8d1111f22dc41fa80310b9500b6109865e804329bc4a6885b0ec600bc00c87070df60b9a005cb57108e088a004c0210016000c00083ab14d6000c005802d05a6008400080bb099a234400a8a6f144e29c43bf834311ce27fc01a89bb15c6027c38a800916aa1b7436d86f1042a1df415f88f10e62025c520814f0eaa1c1451b89b50ffa1ffc322837b011e1da428d818a806b002c001800114d600b401080bb002a29bc538877f068629b410a86dd14a601d2016ca6f00dd008624c8002802b066c0ce889b06e900465398a0f0cfd002e0018499000629cc4098a6f140214b40088457002a02ec0cd8001033a226c5728243097223440058ab508aa161453580210002000c539801114de115c0cd819d1136002c55a85850091008653683ad01721bf449780dd14121d7c044807f0bf21f9a00dc12b03a500465398003017629bc00580010042004422484cd06aa006a008c01b137629cc0018015017629bc0058a2700222804409852d00020d541368ab515de1cf428982df05ba114c2208a6b005a1c5449884d30db6146c0ab80f104b214645748583021628ba010ca73002a29b4256811d14d5006e5378a730b0a012200aca6f144e2804409852d0de6294c5b6839f11ba15744b388bb008a192437682590d3e21aa008ca730006065410788130176004436e8a6a8023289c5378a010a5a0e7c3798a5311ba259c2ae88bb0c921a82001ca6f025e29bc5358417002a010401d84a30006000400880bb00362a4c52881eb032215ac1a48129006a034c486401b93fe26ec51389a915c61eec07c8a73105a20a441582bf066e234431081b509f219e43ef8b0d0e9e21840468b50802b010401d84a30006294459e8a491482004420b89ff017608542128001017226ec00a8b8f00e2289c57180190f760afc01586430f2613e440e88d10fbe264422f8861133200f2008c9a914da29dc00080411cf600ec00184a3023a02ec105821503d207e453980b914a200545c78d1117fe0e1c64a809b0732333c3de88f91bce336433985b501ea197c19e83330022091c2078a27066e12b459e8111105a13341a883590786006c0698384803729cc2fa814308ca0e6c17c801b06d500465138a5109460cdc6fd80bb167a29b408e82150096399c088882d00da2344266862106a20d6420f82ad0ece00dc07e80e8800729bc00189a8800f14b42b28445084a060a001ca6f142634445ff83871826222c273839919060e5426d88f90082379c0ff8a6b14da00442da8a73000236b401885cb1bde0d6c2fd82130cbe0cf4199803b14ee294471289c50402038408e8c95149229042518e7b00060bb40d484011d3a04042748055041a37ec701833b1c1e38441898575061a195442a8385085e106c27e8021000d000e4ff8d1117fe0e1c609888b09ce0e64641839509b623e40208de703fe29ac53680110b6a29cc0008dad0062172c6f7835b0bf6084c32f833d066600ec5288e25138a0804070811d192a290419b84a31cf6399c66780531d3a0ab41c58e8b1d1a03fc2748843059a000c3dd8051105a1594116872680ab333c5ff8ce509fe1732029ca6b007629dc0008b3d094609d42038533144e04441bc802a80a33a2c746895b01fe150c46884b1060e0e42009c0bd0025010602089a914dd01060208a6e809b1c5441682bf14ea13d41ab404194e6000419b803b0946010452883e4808301045394047822e13d425f404191ce29dc5098a6d086223442a189ff00020cdc1368a27007627ac133882d14ea1c9c15984b1148229245358027823a01041068026808329b40b5811d0d861af438f845104f61d3c0bf886910fe04544598a830c16058201dc65914dd00de5368e110f9e15d4426817d02e500ae4168825047500466888010805305dc0ac80f28023022c255400399ca13fc2dc4001800200440ca8003025e29ba000c0030dfe0004001803714dd00863bd87f1134e0ed200eca530681003e30a8a31127e26c446f858e8007000c038400b94a207c4014400394de267c53580030e8a19f452b8a0f0a5a017c03386c1034a156a001c0010022002c537800f082e118c0ca844b08ae11545138003003a03e45a040038772267c20b877b04ca0c142bc81b911722bcc45680211216244446882f9066a1164394818d000602041e38b9114da0ea43058a5a803b27fc2838a270a4e1b0400c86f10ab61bf438d8605050a159408280bb11a2177c1a6400f94de1dec4cf800f141e2b8433e81a70b2a0a8200cc5271155003e008800b032a0004537800f11ce289c3bd808101f200aa007ca6b14da00045378011001606540378e250886115c6418d1117fe0e1c66780a7065e23e46f385dd001e173c6f7835b138a2b2400e8dfb1c0600ec05d84d91b5a36641e282e50c4a2a145c083331cce02844ff899f0ef613fc6728215084a069c02382650152014400c81b9117239ec2538749004216cc2db88a1060610da01dc00109b236b46888d9917fe0e1c008800b199e0f14172862514de) (ReplayFast.packedGroup 6 0x3c00181af002223cc0014011802a001c0078a6f00020cdc0018a6d13661c5417b861d000200141378a230222016441483af0099001e0078a6f000623844ff8a23002a00140008011000e0de40094007800e29b4002800104ea14542038a6a802700ac4f540118006003c47085c51276288c12b8a6f1362001432c8985148229241e580050002005419b827500061d7453788d10fca03dc293853904c21c9c2bf85aa800f29bc0018059000d003e007806f14dd003e00a8001000a0b8405f80bd07c20cdc13a82d314ea078c0018a6b080e04ac00d803f001e105421584c90021003e002801500020b8405f80bd07c229ac00d874d000609d446f833705a629d44698565068629bc3ae800f0962148418c8013019624ec49c8019005e2204453401194da00445a44015800629cc2f5401380061c645168ad2802312540ca8361010a024a007c005000600944c48a6d000209d419681cf113a0c6a005c125089d0016537851700de003c00188f3001602ec5188005000200442518a2b07a626c43bd82c511a2000c00087b10e510046002800b001e000419b83e50021003e00580bb000600140008337002a0b4c24c837500520ca43bf88d30e5226c43ae8263057629ac001875d093202ec5188b4d0dba1c6c10a8a6d0c3a13e44ef8541073a1dcc08986b6801729ac009800500020cdc13680031462002c4798017094628ac557832b069e26a4007824700420c0424484930a86007c536811d14da234c3ae82b3056221a413d831102f9005e4688a6b0006150c002801705ae0baa00bc005001e004c5098001066e09b403c8a6d023a0da41928a750aee266c15981cb0fb9004e005801191a2000c3ae89b1008623cc518848b0222292452082bf0a0a186c4c1858f09020aec49c893b07422e4c03b8881005d003e00589a91bce0bdc00188f317fe0e1c609888b09ce0e642fd8a31000a000419b8e2509fe344473383b3091604442518a6b05ae20a400782c104da12f46fd872711a6011c5368c95190600c4070851104e200d40e682130092013c5608037014212c400880050016000c51888f30916128c5248a4100020cdc08882d71052003c1368727097a234c17b804714d629b4258854308620acc01340119cf218d402081fd044e00cc2d989c50ece38441d1884d0fc5003e5208a4913fe0bdc00188f3008626c4468800f027e1414302861b12d2260c48d872b081a120449c8447172601ec017400b800607d2004c02d05660ac447b400780060bdc1f1400594e617ac001c0030012284a001ca6d0006001453b842300020ddc0908a6a800b000c003800114ee126400b826d04d600141bf899b16c601bc53740058012001438a8001000e29dc001801704d609b424c82d3066e002c0378a6e80172d3c38488d30aca266c2a18a2702ae013407382b4800b0004001801714da150c24c800714ee09ac13680111bce0b4c19b8a6f199e13fc037803b1c4a2d3c38484c9002604c45ff83870012222c60984e707321ef42fd800b039a084c6888a63009e000c0008a7704d602fc260899b0aca234c24c8a6d1bf6012c2188c95058239ec5358c8300620174070857701da28ec024841f1cce00e45608b050ece02844e286350b6600cc01e81fd008a3a443e6895f1c062c5c0028a3319c9005e0048a13002d0046000800714ee000c008826b04da29bc24c805106fe266c0378b6280a3239c000800714ee000c008826b04da0024537849910260b4c19b8543144e01bc1938631169e1c24524872711a602fc4cd8295133a130441a883910f221d4535815d116601445368715115e014a028c0eb03760b6a008c0091426005a003c0070012284a003c0030002001c53b837714da108c0908a6a800f0024003871500a229cc4fe8003102600041368a6f0a5a2b8c2a18a27071a0c9c00880538e3e053c30886ba802313bc45783930aca111446982e30021001e0048a73000629b40038a6e80a3002450980168097085c2388353051500e653686d701d201840b180390e36179c2eb4039862602ac1198038800b087c1678da3000900ce74a80328093368c1f540459d3a2c7a020ce9d0bd900f674e822e806f0cf42fe4035872a136a016c1c314ed006600c8a6e805312641d5402189460fa200bca6b1bf600245378a6d023a03845ff83871826222c27383990bf6325421684db09fe00dc667800b039a00b400180071bce0cf401d8d1114c600d4199806f1c4a01c44ff8001066e0b4c24c8e9d1b5a39ec53b8c830062172c6f7835b138a080401082ed0ae2005c2078635031a015401484e90b7a1b5c1854021801229bc01d8a6d006e2ffc609888b199e002c27f8d1114c600d400180071bce36b401885cb1bde0d6c1c384e7073217ec64a842d09b60734016833d066601bc71289c5040237ec7018c83023a03840388e9d1cf6399c2d986390082159401e89e303f6234425883a300420432020c00917fe304c4458ccf001613fc6888a63006a00046d680310b9637bc1ad838709ce0e642fd8c95085a136c0e6802d067a0ccc71289c5040239ec2d98639190627fc001849914da0b0c5b1805504e609dc2de84c100d216b411f84f110b500f64738a2713fe27cc5248e67001200ec688806f1c4a01c400184990a86234474e888b182639ec25880211d2a1e6c7488e7f1cda))) (q (ReplayFast.packedGroup 3 0x2453581f7000e02c4002811b00de1c240068a6d15c60272004c0b1000a046c3dd89fe800f115c0054005800a003453685610de60072002ca6b03ee02c40068a6d000a191434e835d0c7a190c3bd82c701020afc33a814f01221d3c3288921036a06b43998550800b00345368a6b000a29b427d8715144e03e43bd8a6d1376033c048400581620c8400286451415001647389bb064203ec21f4003801a29b4513854300d60194030871500a50006002849d000a0054003800f000629bc0d783bf00020cdc1378011026e23cc511848b022225d44c38a6b105a00ac2828407097a1c9c04a88d3009a299c38d80088023) (q (ReplayFast.packedGroup 1 0x4001800d14da128c24e80050c8618f415f8b1305ee097453d8b2d00460fca002c00d14da000c251849d04ba26ec2864003801a29b415180030162) (ReplayFast.packedGroup 0 0x14de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808200080a00000841000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808200080a00000841000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808200080a00000841000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 172, 178, 183, 205, 207, 215, 229, 235, 243] 0x808200080a00000841000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
