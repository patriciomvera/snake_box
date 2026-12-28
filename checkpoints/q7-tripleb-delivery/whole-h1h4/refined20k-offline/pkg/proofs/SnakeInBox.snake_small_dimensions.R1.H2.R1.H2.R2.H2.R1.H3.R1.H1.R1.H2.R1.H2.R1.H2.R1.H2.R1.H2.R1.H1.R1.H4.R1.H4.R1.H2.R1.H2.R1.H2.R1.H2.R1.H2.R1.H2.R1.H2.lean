import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10d197) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b634c6585b)) (.fork (leaf 0xea1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d8aa)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1dc37867) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c828)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b724c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc0d7a2f2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x2022043c861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e460881)) (.fork (leaf 0x11219b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c244)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11f80e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x720dc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107145) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x111195) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x129822)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1942a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe5dc4250)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf3de0258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf025c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea5cd252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12689c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2394718a5)) (.fork (leaf 0x108175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x20238460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e82c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1c62ac51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbbd702de)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7506a)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x104177) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x149862))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6989b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x103145) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbd5732e4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1288a0)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c8a8)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf15db256)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d2394718c5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc5d8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5788f)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1a433847) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd55a3246)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1298a2)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467851)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf45e1258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd159b244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x104147) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xee1bc33847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3945686d)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x124898)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf25dd256)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10915f) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239471865)) (.fork (leaf 0xf21dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5e31486208623115c501430f9c3e066c71040d593f2097c06a416b826e05aa186c0d513f1033e4fc8a2d019d0c2e4c18a9b13110c1e1b98a6506dd021e04385bb13f10c166a78d62860736dc0cb8db885e7390417942f5878a12e2163c2c71c950bce1638e4885e30efc17642ef8982292425b42c993660b22176ca0509f20aca16bc6af0d662842169cdef086237c2166c95908ad0b2e4038a7b10090b263e08868858f39140d08e46858b1bac3748174858709f44bf42c18eb62a6c3b042bf8c7a05d215ec8bb10e10aee34f8a8d0d410ae64d489af14210ade3dd87fc856728140c382b2856b21c4555886a82d705ac0bc420d98c2083463142b389a212fa158c7850eb50aa641e8174854f1b8450242a58342144a151c4bb14090a861de845c853f0b4c1668172853b0fe4200806d085a05da14bc99b13010a1631f869e850721c4550886e850326cc40f886884ff27dc03e8241015909f647288e702e909ee4d98a0484f313e425b427190f209c213bc8b31162284213ac38b06e209ce1a0834302e505a60b4885904e321f40bc426d8d460f44245846084d31aa454586a284cf035c06c817684cb293c377426383f628e40fb416990aa05a442c425b86720cd40b941e985b207a212bc319063e05da12ace671ced07160e28cc4848f07146614245838a3302121c1c5197d08f60e28cbc835f06bc5ee423b835e2f6a11bc1af17b108d60d78bd6846706bc5ea41bf837e2f3a118c1bf179908be0df8bca845b06fc5e44227837e2f1a0e1c1c31761088e0e18bae8443070c5d6421f83862eaa10dc1c31751076e0ed8b56842f076c5aa421183b62d4a107c1db16a103f607e8b38838f071c5944209838e2c9a0ebc1d7163506ee0eb8b18836f2c2c0db81bb15f907f60db8af883df27d42df41ed93e216820f5c2d108c107a61c1837083cf1aa453d86a683cb18ec35341e18d5a18b434241dd82fa1664414859483b3033c4fc41c59972000465d402d93f2033401680d082c30584343404393fe0bdc02182fe83872e940bf8ba6837f2f0c5e2812483732ecc5198bb483672f7c3308be0835f2f440c98bd280172d6c00581c103b62e340d78b4916ae2d9c0058b8f16da2dda0d7cb7f16fa2cfc5178b40801707740f081db16b207045a581d9167a071c59781c5036606e40df81c3035e002c73a8e73157d002e0058acc835f06bc56d41c383862b920dfc1bf15e506e60dc8b02836706cc58941c5838a2c820f0cb5b16d507765b68b7a836f06dc573817b15d106de0db8aea83b72d340c88b4e838303f40ec8b3a81fb076c0ee81c1037606dc5868b0f160e2bec57e8af715d603f457441dd83ae2c720edc1c7165507660ec81d7038a2c7a0ecc1c71659075e58a8003162d071e591817d164907160d981c1162106ce0dc81b3160106e60df81b915e106fe0e181bf15c5070e0e181c51ce639c455e41c580162b2a0e1c1af15b107060d981bb15fd06ce0dc81b315dd06e60df81b915c106fe0df81c11ce239bc55d41c180162b220dfc1af15ad06ee0d981b715d906ce0dc81b315bd06e60dc81bb1cde39b455c41bb80162b1a0dcc1af15a906de0d98add036e06e47358e69156906e60058ac2836f06bc56841b3836606dc7368e6b156d06de0058ac483672b4c0d7c9f3159d002e4f78ac08013002453b800a8357002453a800a83430024539800a83370024538800a832f0024534800a800f0024529800a800b001451080068327001450f80068323001450e80068007001450d80068003000450c800282ff000450b800282fb000450a800282f70004509800282f327d44f88a0c82ef27cc4f78a0a82eb27c44fa8a0882e727bc4f98a0682df002c4f6800882db002c4f4800882d71f5c00341698f9e001a0b3c7c7000d05963d1800282bf1e7c001415d8caa001a0acc647000d055630b8002829f175400341418ba2001a09ec5cd000d04ee2e58006826f172400341358b8e001a099c5c5000d04c62e18006825f164c001412d8b1e000a095c58d000504a62c28006824f160c003411f8b02001a08cc57d000d045e2bd8006822b15dc00341138aea001a085c573000d040e2a7800281fb152400140fb800e151c00240f9800e151400240f7800e150c00240f5800e150400240ed800e14fc00240eb800e14f400240e7800614ec00040e5800614e400040e3800614dc00040e1800614d400040cb800614cc00040c7800614c400040c38a42002205ec51f001102ee2868008816f141c00440a78772002204dc3b5001102661648004812f0b1c0024095858a0012049c2c3000902461608004811f0afc002408d85760012045c2b90009022613e8000810309ec000407b84f20002037c137000901b6099800480d304b4002406782560012032c1290009018e07c800080c303dc000405f81ea000202ec09b0009016e04b800480b3025400240578126001202ac0910009014e047800480a30234002404f81120012026c0610009011e02f800480870174002404180b60012016c057000900a602a8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x71664d81c4845b3264116421f992e087a11ecc93041d001e28b823d000e32442298ca0800f001c657451798f614566328513989e144661c850f9856143660a82339802089e0d98bee84372e5c0fe41b387d206cc1198227176e2e5410d41b383662f8a1f4cb8104ab2d745b741bb95ee06ea10bcaf50375076e12a81db042e39720edc1db1cc9095612a83e9042e396a1f4c1db1cc50c3e1878e1d07d2384a187c30f1c4d0fbe1f78e1b07d238421f7c30f1c490f9e1f38e1907d2383a1f3c30f1c450f8e1f183a91b690f8e1818dc0848f091c1d48db2848f0c0c6df4245848a0ea46d74245860636ea121c243048a0f94671424587da33c2121c3eb19fd08de11b824307ca3382121c3ed19dd08de1f58cfc846b08d411b83e519bd08de1f68cec846b0fac67d422f845e08d41f28cdc846b0fb4675422f87d633e20e2c1c5045e114c654422f800e32da116c247045a114c653422d800e32d210fc245043e114c652421f800e32ca107c243041e114c651420f800e32c2104c209046e075c5dd822e841306cc5f341fd83fa08d4116821f177107f60d98be48377083c1f183e7041206ec0fe83ee8a1700f44fb45099c2a122c70b43939b420e346cf42ef89a213a4177411d82fa02141c940ff82fe052408e80fe8a0f00043ed87bd0f4914160be859b0b290f7e35683de8a0705f4038806a887f1e1421f450182fa021403544f593aa10fa18bc17f062d0ed61da8a0489db22ec464837689d7104420a81f089cf28144cb88df1301106620c8a0283bb178c36a81dc80131e440048957119e279225fc4bf1409033e06780d2813b064404e44df897e281225bc4b7140913062608a0489b300043d2419b8336257a0d5c1ab0a39135e05689f683df021c0f7428780020a1a0cbc19711ad134e0bf80fe815302a44fb40ab815627da057c0af13ed0bde17b89fe898f05ec0154139832604e222cc4591405117622e8a0288b7116c50144bd82fe188217fc2ff13fd0bf617e89fe85f30be44ff44bb88c2280a25cc983140912ce4c38a04896300244f244af92fe2812255c989140912a64c28a04894f260450240cd819a27e2251c4b9140912860be8594893f17d44fc44398bee27e2219c5f913f108860048522842310cc21c8a0e807b00f44ff41d7844208445cd8b9d17262e445b689f701be2df45c18b7116b6075a108c21116da2dc45ad81d6893b060412f823889371d64548875c85c70b8c173817285031f04140449998221ad46094497879205ca068c0d113f112564fb80dd0155079635681e4892709a40ac86b102f11246444888d1421011e023817688bf117c50143ef87de2c221a9c3531c7512361a98e38842308445c443e787ce2cd21f1c3e31685120e4ff8039009a0be21ddc203040227fc0bb829507760bfa23ec1cf146a074a23dcd2b064234b2238cc610e3e318a234cd7b10fe35f2048c9ff05ee024417c44578f0a158c3544453993e1e2464e445198de31c46308c6318aa29446264443815227da220c7850ead10fe2f08756887b27fc17dc2ff144a0bea21bc2730985107650183d50912106622f8a5d08ad105e14c84e507f1103643d8877142109e613c8a0488170a5421683fc880b167c058c9f70162289405642ef903e26120e1c1ff03f107061778a04837f190434f41b982220d620d7c3c508da0fe207ec17b0ab1002e0dc8405035e06fc0e38bc10386002c5ad80fd16c62db45ba400b96da07045bb8b8b00162e8a202c1b317d506e65fe8bfb080a06e45f64405838e2ef4118823b044706cc5f441c7844610141088b8b038e07045bc4405974208445c38b7d16fe2e7c5c98a31172108460e38b6d16e9075e0db8b5e838f06dc07e8b64836f0844202840b038e075c1f781b688170f9c59b440587c62d121f7cb050ae22c1a003ccab000e32b21f6cce5000a339a1f5c9ff19e60b7467a43a987d627e46d583a91b590fae6d588cd1b590fa670583571c190d4e1a98e3709a638d21a9c3531409085e72b81ab1cb1076e72f80091cc1070607e8b6903b60f8c0e08b4881fb085c1f483e701f90fa61f18b4687cf2cc44fb807f16650f9666b87c319b10f8e59f808716810f860bc819102ed0f7e31d86a487bb000416a83dc87b7202c1ed43dd851e0a1a1edc81102f10f6609280870e0a07c2198c33113fd04a63518159025205e20acc69f02b21a8a1e7c333065205da1e6c78b0c7a1a7a1bac11b06e90f2e502897f1552261a0e6c05d00b207320f5ca03090e07aa1ddc9ff03fe08041028177064a0e6450743b9830606140b943b393fe0bfc021840107f202641d943b784ce00dc05543b5932a23644c443b380da05da1d5c46708e6283a1d2ca0f04b207fc0fb43a18f8221ca1cec2010212074a1ccc9ff08ce0c9c17f4393830a01aa1c8c46f078e0fe21c0c42d085e05da1bec3df07ba05ca099c9f90bf204cc2fa437984ae0be20b5c87302d621a21bac20103f10db60f881f700ce0d8e101817686c301f4054435d9116223c0bc4359839a28a40e8435788e2280a1aac3cb08b1084e630821318c501960328176855320fc15443539c6a267471b43518f021b843ae4349982e30b21a3cc61040e318a19fc87314fa21b2069c0d313f10cf632e87608677280c1e8848706210c8e1e282b2863f280c1e8848906210c764398a7f10e1)) (q (ReplayFast.packedGroup 6 0x85c1f1430387260c0a11ec5090a3d06ee2c8823c800f14242c881bb000e348211ac59104690eb628481bb075a320a11bc591046d14b62c8852c8413142410441d78a12075a0d9c1bb0a1206ca0e3c509038d083e28485910376083a1f6c50903760fb21d2c50903760e92117c1bb0a1216441178d46876f06ec28483b6875f14240dd83ae8c4f06ec28483ad18f908ce28481bb0465089e28481bb044d086e28481bb043506de28481bb036d0cce28481bb0666315a291c00b0a45152e10b854a861f085c18743ef842e0fba1f3c21707cd150e2fa85428a8317d42a042478726091a1d4c3931b3a0ea2312c5f51b9113f62fa8dca844313f424283a704de0882311c12109a518860a8815302e5187e1a38c6e8c3b02bc51184d68bd326542f4461b8d0e2a1c34046199a560ca4696461793ee0e2c01880a88c2b15bc4aa87fc8c27318410e8c628c170b5416d81728c1316c443643518dc20d443c08a8f0ead18163d681788c0706ec284822709320d22300c477028a17fe22c8a6d08b517f63ee88bb115d17ee03e807f10a917e64fb80ab145202ba2fbc0770406074a0b1c10f007611fc0b145f388f6347c6808d0a8bdf0b1c28d82f30be5148603e89f6860f232445d83068017142429085f717fe05c42f7800a8bef0824005417182e22fb22faca031b860f5c6e24509976604445da42178a12280a0ddc1bb0a16085a1c9c39313fd17ce72a81da8bdf075c0e345ed890e118a2efcb9301be2e422edc5db0bbe05d2017c04b005e131a157c7c112550a4614882af050d00ce01984c68bd71ab431c81e68bd3236425c45e789162002141c9b30505175e27c84c280d70214035414188ca283a09ac135028210e22eac6ad02f1174e35786a28ba3021c0f845cf936e16e443445cd8f4e136209dc13b026210e22e5cd6f1b0506de5b681b68b93342c68f45c789ae01040544171982205c4609428384e20cfc14187b90b5e05e220fc41f14b2108a2e2c87d0b5e21ba2e1cdd51bc9085603b821508f916ae0df86410b5516fe61b8c3e86bb1344261414f9af60d746be413d829e04f442c45bd821e0ffa0c6c7f512a21034439418b831606340b945bb810602722d9c801153e200a2c8ccc705363322215c42b0b2104de439813710d116b631184bc8b57045435345a98ade27e22cfc59f0151169e5c98b9101d203bc0bb45a5897a05d22d1c17904e21ed443a45a19ae6361a2cdc487097516562ca827110dd165e3da88068b2b29fc2d885888b270e1c1b841198cfe046434245918852283a2c7c71b02f1163632d865f02e9162e61f8c54878f0f1c5014585940612242c2458793f2231c2c3458984e205e43da88728b0f27e42dc856f093d1616501814b0621160e40b8813142116063b4833c8aff016c02b80ae8afb27fc23b803b05ed15ee3b4865d0ec503ce24584870ff903c607980f1141d15e633581450ead15de3ab8a8f0eb915d64aa81be8ae719a433381748ad319ac22c4565828605ca12ec9510d661a8a11cc25d047104a63fe880102ce04a22b0c6650cc605d2146c02f051915763c48087093d0bf617c8a5705f9125e23683c788b228fc25d4361878e125a146c9f704960d820cfc28d050d06760cf819d02e5156e148828686ab0d5423645598062053426345578bb212822aac2e905d605ca2a9c8df11c205d22a8c8df0a9f1eec26c429b853627fa2a6c65d0ed21d7a28ec6690bca1d5a28cc46d14060ef40f542459b8e368c12245179afe364228acd571ae1144e6ab8d6a8a2334c46a3450f9a0e346a1f5cd071a4108f611e83ea8a1b319c63e445398ce320a1f6c33318a10fa661d8c5087cb30ec62b4233846630b20d9c1b318110f865f88c08876f06cc60143b197e2300a117c20f08a634ca107c00707da3472003c3b1041e08bc0038cce87630f94684420f875e083c28b8c94875f0eb428a8c7e875b0e942898c68874b0ccc2888c5286670ccc2878c3c866708cc2868c2e853f292426684c9074908ce11382331831089e0d98227180906ce10d81b317e5066600d8019076e27da015c00f001a05ec025829f005501ce46483ac80d705f4039819900d50ca6199880f10320ca41f0425593ae168a0fec3b1075d06de0db8b8303fa0fa45cc421b836e086c12a8b8486a714641a9430f861e14722a5c5190a3915266f58dfc8a8f37b46fd45459bd637ea2a1cdcd1bbd15066e68ddc8a7f366c1d4453d9af2363229dcd771b1914e66bc8d8a8a6f35dc6c545359a9e3592299cd271a7914c66948d3c8a5f34a469f452d8486344a0e2cc89038914ae64581c48a53317c639452798ba31ca292cc5f18e9148e61a8c468017002c61245218016308a0dbc521036e2d82290cb5d16e5076e72781da847739340ed42319c9e394a111ce4d1ca5071e0e38c0c8413071c605400b838e002c60741d784122fd20e3c521044608ec11881d7038e2efa290c20917f1147e1048bf683b739440ed42c79c860b1a1a9ce3306a514767188352891b38bc246451b9c5a1232187ce09061d1466703830e87df38141f743e79c060fba1f1ce0107cd0ea66d483e2848f369c12343039b4a0c0c1d48db086070c0c6de44539a320fb61f28d0484873354121423799a608da11accd104690fae666822e87cb001c1f583ed19960f9466d43ed87da33a21f5c3eb19ed) (ReplayFast.packedGroup 6 0x9dc42e467d872e19f22b2c1470ac91cf628681ba8ceb27fc0bb80370ce91cee14c82fe8e73144c12245f7821e092c2fb460f97262e44308860f14211cde1d183728e6b2d6c4fc8b7f0bbe089a22dc47908b51c3e50183c5092d16de0ba85b709b103fe08380fe83f70d8c0fd421396b6084a2e0cc4118aa1c3a267c6251a450bd626783c505ea293426045bd88de16f212ac1ef03db07b412a85c08e63214c55388568e5f11dc22d472b829608e2394c07f00fa215a393c149029a09ca392c147028609ca205c295081628d420041d386fe074a24dc6d709351c8e69583cf1a591c8610f8c6b19011c7e69583531a590c262b883090ff9087e2a1821e8377150c0dd422d8a8608b2295c5430a5507162a181c4841f150c107422f8a8608ba339c6731405179e24385e68cc7230409441e39062198a0efc1e303be11f214bca05104e0a5a38eca0513aa20c4257471b821a10bc1ff45bf98de114423885be87af0f5c50146a58ace1a9238bca0308ee051422c46bd8fba1af238ac7b510f20c72389c56f0f0a0562388cd2b103234b2387c34718d5161e2c3878b13f11c3626681aa88f311e44ff45818d9a1dfc3248a830b011c2e2048de08b3700540088272826321f4098886e8677280c2cd8a3b067517162e285888e131d9c3b68a108af7159c35886a2814b275436b857a80cf097c0fb806703e1028e05180a505ed1c1e0d7846d00da100224fc5b5093d16ee03b85ba8d2f020c34b4705824a07e2381c20503fe283a380c2510ebd1bfe100811b03f11b6e3b287770ebd1b6636c86db02e91bf64fb80d70d391bee502883b095d150e64782511919071e2a181c70df2301a0e3c1c7183d1be66088c1314862ffa11fc23f028a1272303c6070c1a05e237bc18307aa188a37ac07d0496072c155ca4503910a1e15582868de727fc236828f05ed166e1e8859a805f051c0174323864628121b7c5d90bba05d202cc869154a21aa02ac8c906dd013e02a8059009e0272378c9ff07060a6402146ed97fe0ec2317c859071b0e344ff41bf8ade06fa11cc1810471164634c854188d2360a294c6ad0c5e1a121c4c27102f21ee443941d38712283a0dfc78b037d07460e88a2b03a51496294852518c2318c62c8c4d14a113f62748995097d0e4e1c984fc87530ea427e42358752150210fc21f046908261048c1e8a87071c61044fd89fa150a181c4fd1bb5090e1818d7f1b2908de11b859104863452373c2371a21189611b8d0e86070c0c31242479b32091a0b0c50b02c1094612889f685c309040a5823885230b8419a82908c8b13e432241638496058a371ca0312b20ef425d46018c02280a2a8c8370aa11b5636a85990aad156616f8558892f280c16c849688c3122c23042fb85f627fa1a9c80f079e20641a942fd85fa27fa28cc519140507b603f81ec87c308f41f046df93f2020c06846cf82fe05ca250c6cf09411b764d984aa8da7266c25446cb936e12a21e9c3d307aa05ca364c6d7094d0df61be82868d8f265450245e9940a207c4d985e88d8b11b422c46c39b2e091a360c56f0d3d1afe4fb8031015d1af62b681288d77207c4db886e8d73207c50246a58d621a9235bc25f04c518de02580d28b5b18dc2d644a18b321282355c3a306f51aa61c985408d430cb41988a0e80a327e40688a270619013e0278051039d1a764fb807701611a6e6c186998c4a364c181405d803e005c3ad87590f122a5c1b6808280b71a543ab405980b201740e7405580aa016c0e74697803e005c12f836c8bab1ac42ea46958dbe1b740ba45bb803e007400b83630b751a4e00f801d0b4e27da348c76f0eb62a5c3ac43319a560cc4696432d9a5a34ac19689fe8a2f34ac5318d2c848b145c122468f8cba1dfc3af468d918215bc40045979176165a345c9f91182127a06fc0df13ed107e217811b083d187630e89f685bb0b744ff40578396015c0e8421b98aa31aa0eac4e500fa0752109c9f716da086a106c213041a283a2ddc2670b750d8e100836288370cdc26a84c2811f106c0478422851b27dc1c3828d13ed18e635686390d4d12fe50284f9030e12fa2dbc82f106605d2250c8330b6e128233cc153001a0b7c01886788d0727fc236829505be19f601882f68cf727540ba82c50bc61d5a108c0db01ba0844133414188d605021dac9b3076919e626381728cef094412082b08c9709f4325467593fe11b41bc43bb877619ce23689fe8ce313f46ec466d8bca178c0ba466b810e21a22b0c5e50ac1199645d88688cc726dc4c5456181c2031c2b043bb877627fa022c045019d01fe03f89f687770bf401b83ba8ac31da42b0875886f327fc16883788203040410083588cbf00dc2fc42fb8126025c17d465993fe0a641d946578f7e13620fcc1f9145a07d232ac24b0395194e1cb863a8ca31b5c3b4849a874322ec1d0464f8cba0ac2326c03702ed14763bf851c8c9726cc4c546498efe1532323cd171a6e340c2874645940a13fc41884a88c8702a402a80aa8ba71df42e9463b93fe0a6423682f68c6b15bc219463181b60374507457b8f0a15ea17aca05099e0bd220bc46d082d0b0e50289b50585086e0db821b0bbe2df22fac4d10bad14fe12d85928a3f1e243bf81f88a13033c1b385f8856317841584353832605e210bc21706a50e4e1c9853e848b17d41c9824487c7))) (q (q (ReplayFast.packedGroup 6 0x12ec23689fe90d7154c2534841940a09f442048678a860fea432c10706b121860838172884f0ab4213485b823209c242cc553058a129a3f6c9f704961fb2429c3050a6d13c60c384f1040a07da428c02f02e51a163b486330d09213e2ce86ee8477167411d484b842620a214bca050dae275414b4849940a1b5c422c99b1025013e1b1804f02ed21064d983ca81ff060c07f409d80ee0272365ca050dc21b2a369ca050dae1b4a1daca05103e0ed20e7ca0f0e0609240e7434d869a164a028c78900a112862f184a0907f09c403f88569047053441147758e121dd43af48399bfe0f9a0cac1950a0520ce0c4818f0ec1013e03b804e8e5f04fc397470d84a202a210dcc3f04361e92239c4730e1920a61f084990f992096086835900de0ffa0f1c6e10aa6078a40ec2011039208e0a48172903b04341ac4819878a12ea40ac6d70ed22042409c4a91566129a36fc9f901ae1b7a408c75915021d7a116cc6b0459015e02b8176901700ec1c580aa8fe328144ea877a8917122c501473593ee2db439a47d79a7214d2238c73d08e21f223b5c8a7114a1d5a345c38b06e116a612d87f08b0f16a4345438f93961dac3af423189c20e3a0edc23103b5127e4378a9f10d90f360c486d7096d0dbe4fc856f118e127c2c383cd06dd106e0c3841a8c2b1f044638614843f114c3eb821e900b15bc099449f8f0a199c2b9836f093d200e2b284589003360c123466393f21e1446086628ff71b9c6914395872a1c0a2d2c5730b491fae26687ea8ff308fc5be41058286041205dc0a7017516ce2b388190b6508be4ff82d9045d163e2f086fd13f108ee366858f0ddd088e111823a8fef1b343bf876083c727544ca81e28227044c0bc46079726181c5c84609953e18223fac1b707611fce69c867c8fe30e0c1b847ef84e609e23f6c03b071602a23f5c4c90c61070e12981c28b2314542c847d1986e30fc1f287d08fd335d46c347e7877e134425f41bd89f2061c25f81bd03f11f7e0c982668f9330dc1d2873d068d101e20384008f1b135425f478381ae036c06c87de86571c0c19587c88f03007c041836c8cf3158c351452b8022003c33c42378a5608da0e2c1c5046d14b6295852c858f07142964231858e08c2111c2c7044514d63c085348df71e046b0467d8f02357a104c2090f19071e0e3878c845b321c116465b983a1e0a0c6c9570ff20632136c47904d902b612880ac8a9f20742a745ad8cfa27fa286c6fb14090bd617a8a04814b178405242e183020b821e0c65b0b590586088816085230f0414841bb8a1a06ea224c4470892099a022c9f901b201123f2c0710395140603885008fab2e4c5c887d50b4d128e26884a28fc7361c6b38d7280eb01d408e46278c4e06ea225c44b1bdd1e664dd87988fb331ac22945c18fb217023e4c7c906c50eb66b38d6e843f0eb410f47e186920f92286c3ed068e14322e5c5cb048d1e3e69b878e8fbf03741df854305391f663eb8c6a817702ec50747d788e23132323c64703751f5600286068fa70c0c6f347119a56204c6964647891a1432301cd2b1a5a1c4430145178f1e145c32347d1868e31aa3e7cc850459157637f855c8f9b306c3c147cb9a6a1e3a3e4c3250e051f1e1d883488f8b29140f9444b889637c23dec34918811ee63c286c0891b0d241f442f3891a0bca3dbcd0d1a3d1ece1f4873c8f5f34d43c78d5a8f5335bc34d47a59902087a3d1c34918823152226c4e1141d0ebe1d781ba8897112c22681768f431dfc2f54597901e165a2acc9b70b29012602485588ad715ac07e402b806200aa263c031098d1c36127839b0e191276120849c8dab16d436a479f8f0a110454a875a88f711ec680438f871e06aa228c50f08a11e764ff838b05ed1e6e4fb89ff087a02c404c82668d9328144cd86c88f331e1c25847978dc21a3a3cac08302ed134e08384d28b0734ac2c18d2c8f271ecc2e64719840a07fc4ff81d30e311e4646385c48ee707940bc856309251dc6356862d0d0d182643e86088aa32ffc2a8437f873e0dfc1b946f78e0607e22a8c3b70aa117be2b680fc8a9f1eac2a743ef87de17ba2a8c4990691041608286f689571eac2a8421989fe13e4255411f98c2086463141138226047c3514139823604e202ac8bb00a9180e4078178813727fc0e98a0f05fe026c1bd451b8a360bca2a1c4c50996283a288c77116b6180a228c4510a21001e3b88b5b0a86001a1d6cb5b0ee20eb229ac4510a690c16228830483672d6c0d943ed96b61dc41f643a596b61dc41d243b796b60eda1d7cb5b0ee20eba313cb5b0ee2189a119cb5b0ee208ca113cb5b044d06de5ad81b686931dc41a443338ee22d6c19945238ee2148a005c771001630d462442c78ee60b1a179c77305e51e3e2288d4a8f1b1dc461947838ee230c23c0c4511a991c6617f804301320d8a260ca0509822934251458f8e32163a117c9ff071615f2107c77108a22d6c10785110ef208ba2f7c773061e17ba2aec11b04020dd42ae81f488a7114c10f477d940a265c36446fb89522ac437d46638266198a3bdca05104e1b4a3bcc5171a2d1dce71e84ff1c7d11466a088231a85087662d84508433087410c81768ee3309c0c48c288c3f313462c861e8edf0e2c1b84401880228d41fe476586c611f201cc03906f11d763388de68ea31f6c3ee81748e97) (ReplayFast.packedGroup 6 0x155447387c1136627543a7874312f2057438789fe82bb255431f8285055e1a9c2b3815d02d623241b9838b13fd0ade4aa857b03ca05e20ecc1d911920ada130c4e904c111c623886268a6327fc14c85ac864314c4009800d13fe0c8413a491185b209d2298c81f136614c40438343032901be03783588a8314542a04095812a0fe2487c9f902ee099c01f80ce921b061c1ae490b803e005c120836300ee060423e45ab878e12ec2b4848b0b55242614d822e8e5f280c244872e8f1f281440f89b7061519fe01e803b0cfd1d863af8a830ec104fe237813f08bd0756086836303a9145e28b87ca8d5720ec50242a3940a13441df8187054503564fc826701a9135626a84c387a2130a287c7cb0f1e1de428744e387161aaa1c2c9f700e21fb2126c9b3112106ae271824d070a06aa1cec24b07390a5e502829715661fc230ac27d14090b9616e82e50c291a962bd8a890d49241e50182d90c01037e5c980df17210f9e502881f0da50aa633883e681670aa4161403581b200d4059473787160b3c39b4905864e11f22abc6eb0aad240e4ff803b08ee0e2c16c8090911b0b14446490197fe126447c48fb8b7e1f3a1f8c3f107ea1e722d7c87d0b5d0af604382bc8ccb12042428a0e8aa315441f4445b88b6280a298c7c10cc90ab6156842d084114be29785310ef2348a31ac63513f106fe4aa81be8763084c1d846ed836e1bb247ccc070f9915b6272881c8a1b27fc16f85ac871b21741c6856c895b13fc41d84ad0a1923d60558091114509864d9881f1315094e1298261141d1bce4ff838b0de523c63c4877f03e521d643a885691df122c360433d8f0a0cf2205c40b06c523b640d885c8fdf22ec3dd88688f673164637471d8aa21eca362cc37068e0eba331c7ef1409114e50286e90e390fb61f6834708a5188e2b786628b0f13a4268881288771b145014435820e188a108c211086a10ec31841138e26044a219c9f90f0a17842c34127826610cc093817891d7046c21148e98cba10fa1f3cde70a8e0f9a150c46d05410e46147839091c727540c4865d087d237e2408429084123763ed806480b71dfc02d48db93f21784460813291af280c16c881890eb0a6c1174819940611b440c456389d21344413881284d3158c35882688b6316c443e887491ab061c1ac443993f215bc463878b0b7210e245ec3a70c61228e321804705f9112622486308b6f05d43dd85b69057154c3be480984fa1c723e2ca05105611aa3b7c2d90edd015613980548b1b2814413846a8677280c172833a8adb215c03f80a881fb021c2dc81f481c322ec2f287dd1062038445789d481c303842b680fc81c3031c070858c86430b6450140fd93fe17943ee8a0305b222d43e088bb08da255407e43158f8a07c207ec9ff0ffa202407e832111450c4e18a8313019918262d8887d136e207c30486ba806715c4019480b8efe0cf21eac4ff06450c4650183d506211bc627c880a80f327dc133807902ed18ee4ff82d90de1111e4ff82d90c750a96102844705490fee38d8a5707f5128e2518a048c5f18bc14d82f6911303ac07b8271103e215a410c0f901ee177c30389f885df13441778a048657021c1954209841230440e381d717da290460941578cc2055a405c8bd1409087e10f83488beb032c44441bd837a28122e0c1870be9106e1e8841a846708cc2e0432f84660cba3ccc80b13ed1cbe3978a028f1b254c3cc45f18f1a2812259ca0509662aac253430b86162812280c7890be103fe1e480fe85cf0614280402f85ce00ba3f3c7e714091b5641086d4914b22946bd46dd8dba2812469ca03062228ec25d48d188da12ea467c24708d2360a466c29b0bf5232e2a08246918717540f348bd89fe191455884ae9027204c50248b9936621ca212c48b0ffd0fbe6f98e2907dd10862128a390841106e27c841a914b21fc6be480f8f6a1ffc40782fe9147142c17c48a187021002145c28b050d225e3ad8a950ead224e01d89fe8c2f185c0b948918dae265c25c4887932a221a1bec37d02e5214645d89b30f8220c409b473b93fe11b439d47c7940611e422c47a597fe2fb424c87c689f712042428630896f13ec4db84b683db07b442a428985120a1a14ec177052a0a722a6c6d70a9919ae4fb803701b202aa197c5c10f490cae45d82c8856f19ac186406591760ada026c04d00c90c9e100820306560c9c1978176807327fc23b8017003200e230ec27d02ea0aa4283407980f21872171c2e310a1223e4cb8553131518ae36b81750aa618ac2d2488d8ae610fa445c7770f0e10323a5c40d0e95222631f85a49103092c1b1804f02120d621c8c10f07210a8e1518a048b7f30fc30f8c5b0b7d0d6e14c835a827305dc1b181388b83084c11e8c070f9a310419985c106910f9e6fb83e71101221e50289d5104e129a10fc3a5043d189e62686268b5f231c2d78874910b27e45bf85df076d220e1de83810b792206187851b044517c604385f1019918ee4ff83830c751c7650289b30e39194e32989fe90ef0a0450248718fb619b23e8cb6d13ee27e45bf85df0f910d26109823d180e1f341d883490fa230dc1d2834708a521b60c4818f0aed21ae310849c891f0b9424742a389f20a8a1fdc10d085e0fea235ca05132a21aa127c81d009d08c6235824f0461123e1de848e8cab043c32a448f891e)) (q (ReplayFast.packedGroup 6 0x11b430b864305fa23d417b807f0326207414d84e90b6e0e34444896f04e20d4c2bd818d0595082e4fb8521070e1c320f9c9f70a420e1c38641a583e6069401383bd097507ce23689fe834b054c50289d50cc210fc01180270022003c0bd800d08aa113c1058a05104e27dc4ea843f13f209444ca85ad0b0a163425488e10bc613fc33d805b0f1227fc1c585f90c2e02444778505034a099c043811b03e5082e4ff89f7071627e44fb85f901ba036c13a820b04cd09d614a840101320c02105c4850e36138426d83c6840b28144ea82db0bc61d620fbc5e10f3d074e3c4877f03ed06d64158a048347007c00e801704a21da402789f6833b03bc4fb41959a16189a07ec9f713f2177c5b68b7f18ee12645f687d10376160462640df88de037a001c00313fd037e0a385fe81371c942ff40638cba1e82001c3d100020b64001843b0c42018c4fb400380061dfc00189f70e1e0b6432e86e1103e11b42f586e30d4a026c1c5881f05b225b44ea86cd0b29026e2bb812b0ab1018e1e882d90686004c00682750346000c25b85f5010e065202fc0df041d000e4fb838b00060b6440c8481090a122c1e8843b0e1e13e4236800105ee00c40ce805f13f2018c000870f07a20b6421d881909161214240800300be27e43dd84f9071611b417b8031033a207c17f84a5098a132c34584ed09f6026c3ed8807061209641058353061a21f415e4063886e018403184030e3207e202fc3d105b213e41c5846d05ee00c40ce805f01fa12941b880a481fb0f44330843702a21da4468405f89a208c421b832700c22352001c3d105b210ec3308819090a122c38784f91022129425a87bb000627dc1c5823101fa27dc118838b052a13e416c88ef064e00c40fc88d500be09ca07ec9f9118e1e1438987b90af609c4092832701fa0ad2001c3d105b210ec408872500020d0c310870f096a207c33088190902121424584f90ed21b5c46889f900061c3c1e882d90876204400083430c42206424586610ed223444fc84b5052a13e401186ff13ee0e2c13385f8800709cc03181f90006266c316877104ca142c03f81ff040a06d40e98442800708040fc829913360a5414d89f70716000c01b8362800715fc4fb826702ee02bc001883e91df27dc37f82670bf1234640f88a38f0a1c4c264857b0f2120461e884f9121913be68683ea899325b44b98810826303ac0988168898713bc26484c2878f280c1d583c691230f5c20c848914050a1e0b9825b050d1e563ca81fa910f24ec0bc411393f215bc08986348d170b6434547238e4627fa404c7d7101214d2401c257002e242c03b82c104a21d9212bc9ff02ee095c1c5880290e312643fa848c905f27fc4fb824b007611fc47a48298932123232bc7f30cae20263bc8d1e808b27e41d180448ee71e1432e87728df30ef424382d111a118de31b89f88777280c2aa831e864f0eec19389fe8817080c1c0840a889b136c226465b877a1002109c2130f9a196c37c83b08d9b23241b946498d9a192224dc0e70935200e01b82fc8ff31f8439083468fdf1f340b881b68f8b12340b883e88deb139437a47b38302238a1c4c1370711124624885d48f4b184430f420b84b2082c04181f689ab13e40c384d48ec70ec4246474f940611dc40147438dc21d5a37dcc4d068e3154116456793f217842b341b7836e1f3432d86f90fe91bce23889008dcf12643de42c78a460b1a33ecd03047d118e28886110a4a187c23141b388e206ca32bcd3b0cf9192e69d86fa8a6b34ec29a452f8dce14ba31fc6e71a491896312852e8c4f189469242098412310a311c2091889002e104800a838f071c6214611838e3112288c1c700150f9628883e487d314441f443e18a223102109c21307c108f6109823c836f06dc1f043ed88f2122c25d40ab914602aa119c23307d90b6e4048a0480670b6c01945b78ea216da10fc233043d138e32e87770ece1d8a09fc13f14050b3e16784e28c030ba437945f5905e1fba2e0c48911dd16b64438a04886b060c21a42a589b60a922c2c0e50f890efe4488a0482670efc2e041138266044a2b3c62313f10cce4fc8b7f0bbe0cca296c3d70b090b1e29282c688c71f3c0e242c791f6071211fc23f038e084c11e423f88c614b41638a0305c208fa238c1b7047907c60f884ff0f2108fe16c8471188a08746208567047e084c3d2456796fa06dc30087a488c70b1c2318a0308e30b844808471047a2fb43fc81b6858f31dc1638463042608f4414890117da280c16c872e8a6331341a387b288e3075c4804463801631142924441877a0ab2218c7c111710fe63338440878f199425d43a5874a11c2190cb930c222e42189c08709fe127a03ac33900e90abe535853106c1039e07389f6850b11bc2b2846284c3061c40e416b80c20fe2081c8ff0cfd039e4aa8a0301ce11b44ff40e793fe280c09582d902d6039c40f83c5078e12ec2b481028257232444f815c82071f044d988b910d204dc43c808702560adc3c48a810e7e1d0c18987fd020605d413e864b108e195a0b5ca030f82039c40f83c513660b7443889ff071605741b888c9096a22e4434813710f2021c1e384bb0ad20adc3c4877f09d505761c582d906e5039e4d988e70dd205741308a0301ce038c1e289550bea18fc08882af086223f41ff846d13fd05760bf8a030642) (ReplayFast.packedGroup 6 0x11b40c0852308160284042828f0c4100b6043802c85e30bc4502450b97fe142a291c25f0302007400f869714721e5204dc47705b2026a290c6e30a371a942ca42078f9e0c0439082068a2f08b41a340558d4a054c0a880550b29144635281788a1b23143c6450b97da12643b1432f865e356a0e1c1810385102e23683bd0816098a034c55300d10f0e0a883c28a130434217813887df37dc1f744659bae11920f3c2d703cd0b6e24c82da8a0f340c107450588d21a6a280c23d1201139e502883d09cd13b650289b709d913de311861e89db207c25443ef88c60fba265c43504450f964fc8b7f0bbe0f92262c4ff0ba112de2fc869d0c9905c60b88212834f181c0d342438a26090a1f3ca0513520f9a0b8c17111f106ce0db8171036512c621a822289470b4c23144579baa115a23fcd030c4911d63dd85ce8487360c12143038606151a232c3031bd1118e338854688af19c46f444559aea3622227cd730a7511266b98d88888b148c29344438a221492005c00b0a491106714854a861f38a418744359c52146a211ce2b0a9508ee715851a8263275450240f781ee04c20eac01903a903ae075823a883b004c29f40df81be280a055c0ab13f1067e19a819e880f17fc50143ff8df2280a1f2c3e107c906ae23a81aa87870f0c21a43e184260f82035c33900d50a1e305828687d70fac50141b383661f32182c3050a710fae1f583bc87fb20c44ea86f087d727fc24b43e392ae12c211dc0f90475068635081a10b050f764ff82990a190f1e043843287372db4442436d90521cf21b3c82308390b5616a836686571344195829c86cf00ec23f828f0f390d6e2c187ca865f343468f85168657134438d420798c6081c630430d8042007c39140ed81d603b4301430981f203ec3014017802e0064391424d940a236412643019a0606ba09fca0309120ef409f419b833624f444342f787ee0bda08acb7d0375042e08a810b0c350bce4ea881485db09cc09942db8fc20332154c50f1ab509d660387ee8223313408842478f7a1bea105ca0507a2198a100c7cb0c95067e16a819e80f70f7403d8406835f342c0d741118f7a04420dfc7bd0fc106be31f8656835b0bcc6ff83e2827b04f44274041802e1e02014c0290082033a0d3cd030932083a0c6c4e506b502ae3c2863481430e0432d4069903e262a013c6b108ad008e013878513f202ac02f80230142061c26889ff08da0f144fb818d0bf211cc100810d07fe1114224806909ee07e2050c9ff071627da013c05f078a061c26880a102a6053401180270cc2069c02f80a101ce0f1417641a7903627fc23681ad13aa12ec26f848b09fe069a0d6c9ff08da225c3ad89f7103a09441c588f4834f07942bd8271074102ae0a9814d0142198405581a7031225543bf857b0ed6227c10541a782a6008c02f89f7015617844ff89f90b02134423683c5104a0e2c0c640ab82a619840a6877f004e008c02f80a1015627dc2c084d113fe11b41e2869110da20941c588f481571dfc26889ff08da0f144ea8a83097616ac2458639034e06b44ff82950efe13444198251015627dc1c589fe81571c6c05541ad89be128c27f834504e20e820d3c9ff08da0f144ea84d105ee1c1c0d78401048e069c0d6879b037e27e2123c3690945086e62683470c8d082e3d089bf0b29081630f85bf0b0230da0efc3470435030624c87bd093231dc0608581189a044662a80cd868e1c82050c0a100be0f1417640c1986e1fe2051c5410d31028602f84f913ee0f14011802702f619840508189058a1b5c3708003083e0694099836911de27e43c285e1100502864fb815313aa00940118661087e27e405080d70106033c18683670f121c0432140a180be13e44fb83c501420dac48640a180be0f1427c815313aa0534330843f014222ec4fc8003044220c4012817b019e036406e80db0702028c48780050182054c4ea8661087e27e402f844f09021e0c14a89fe8183108421187c301160494102897101821e2428080cd041604442d285e303ba14143ac825103bd082e1e2886708ca10a41fe420590d204dc28088c2831b27dc2fc868304cd03064ea875f0cf6079c33784bc8147054c4ea8661087e27e402f822109f20f1408d8423089e12042a1871a814327e420f81a50746243a02fc66102f6054c0c6805f140a27540a682b1028e1e5c4fb82051bc2359c3ac88a718ee2fb40eb89010c22187c3e7846317fe2dfc24c8b6d13f2177c197852f01fa343431f88090bc6008c0138d0307d6143c3258d730a7a02842358dd0814337fc4fb8e2905a6194c6a984691ab635bc6c38d830415017e502817b00be0b143ed84aa80bf05ec5028153058a19840138023004a051c5f6814d17fe063463b81d7120218444ea87970c3e1f3c23186d705622dfc3fa84990f7a30dc3fc852f068e3134246873d1a1a18fc4048d0307d6143c32589ff08da20f40c489f91c5227dc5b685090ca6017c06c80d71aa635746ba853d014203641b380c101721a0c1b68a3903f5028612388e50a0e0cac14d80cd05ee10f4051826f01420e6c4824247889637446f08dff0a2a15046c4820b848e08d415441a5890e11020c6c14d0046009c008800f02f6003433082510eda1da43b381a50e5a1ccc1058a05058a20f437486eb031227dc4ea87db11761eec45789ff116a)))) (q (q (q (ReplayFast.packedGroup 6 0x19e501806705b227fa033c9ff1406019c2ac815302a20bb2035ca030ab2054c0a8891080cf019c28c89fe80cf28144cd86d707d6207c03389b30f820a5c40986950ea627fc4aa8a0302ba23240f2857b0711019e6b38a0313fe0e2c16c89070cba1da403d89f916fe021403d89f9093a27fc1c58a0305b201ac483807b13f2097c09a83730ed21974115822508da1b8c03381930ee200f447a4067919218cc4fc876907d619741c58a05103e266c09d87450af609c4081859d080a16240bc80bf017213fc002806701a904ee3198769140a207c4cd84630d92167c25588f310b502161de846d0876089404281930ee200f447a4085940627fc16c83bd0876340c68b83eb17fe241c5f681d7093223e427b87f5048e133c0358d5308d219f434b88531bc2021450189ff05b20ef421d822507d611b41698dd11a06345c5ff890717da075c24c88f909ee1fd412384cf00d6354c234867d0d2e214c2ef838b1bc228144cd8c4d0276180c3f984491ade1ebc2e48b6d046502166c7830f0d8616843f98017010904ee0c8887d0b3a1cc414d81991141040e42b8103095504d632e8a05103e1b5c4ea87f103ba0f9c4d785e50bfa138c45988b10b5a09da03dc3eb13fe197450182d90716281440f87850ade02941b9807b04be03241de846d08761b8c11582bb0af61c4c09281f080f728144ff890707d602946c7878517fe2fb40eb849911f213dc32e867d14060b646818d671bc201ac234881f1aa6345c5be87f50d2e091c42984cf026a231c1f5856f0f0a1da432e8a0305b2281440f899b0dae18cc03d83bd08da10ec371822b04520aec2bd8713024a05e413887b5052504d618783bd08da1b0c21d86e30b4208ac114857b0e261fcc3c8861909fe0dd203dc13502761bba035c9ff14060b64035840708d901ae4ff822b1406054c0a8825b044a281416c81e907060ef405289f900d618840ea807b140a02944fc83870dae01f41fe84d70172099203dc46d00f612ea2acc68b140514ae4ff8a03055e10ea233ca0308ce120425d426580ce099a0eec99b0ed21b5c4ea86330b1a07742cc818104c9118e3b486330efa23cc33f42df8b7226dc2d1426d97da21c2085c10b04d90b363588678819b313423180cc832f054c16f82cd0a55045e08b81968a5705ec2958571057618f42ac427f8fea1932010c241030209fc01082668c8f359c323430f9ba20b4c18746af93f2230440243c1878205d2353c78b0bd5118e3798bff17da12643fa87a2861f1aa418744498892118a350c4690fd11a76070827c85430a845014699940a209c42244639002118a34bc6250932091a34ac7450da51a2e1e2843a8d070f5c25d4463846a0c3e3ae8463061d19d668b87fb0c710db608f836c8997047c39e44b188ae12c2187c613061e132a258c4b105a5198e3e985490882198c0ed46718c2610d2258c303096111566a9832f1ade115436183930a0a19be3e985490882088c331c435089f184c169401d9a2e133c2e48301089e1aa42a28441044610d4309875d003a1b0a282cd53065e35bc28244b18882184c25846619be60b4a32bc6c30ca71d74309400b8412002a13ac623001505c60b88622827309d4311401d88d2168200cc10d003a00641c081388c9b06fc066411f861a005c08f464b88d21682323c427075a35bc467463f93f2231c08946399a2e17d468185c88c5f345c3db862e841b17d429b85c9065a0cc41068720855313bc15443e188d20f82197cd17065d18d60f282708c5f340c287462d9a061312313cd0305510c5e0df851685871a5418b41b3986e06ca003c21f074a343400341398032007409c40cb940a032c161441d801a10720b8c23d02e2140213ac6f308e209d230fcdf910710c3e6fb830e8c2737dc41c45ff9bae379229acd0d0c7d108e6ff8422888337fc22042179bfe085a227c535089d14de3eb85368beb14d429b45398fae14e21f0c5350a7108761f0821c8ba31ef410e450f8a1e192a262c50f1ab9109e3e58d5c85b70944120875885270c7426241b383660b6a143c427140907561498286804300840ea42ff85fe19d2285c50b14090f564d983d48aa31f142a84333866627e45bf85df07c10b5616a89fe836706cc37345cf846e11fa2dbc7cf058e11fa2d6c2d712961a122d5c98d1352262a2acc7510ab1169661b86930c261c7202aca0308da0b6420386e300a90c5e18b817483a7074c353435b9ab61ddc1ad4585940611dc2b284068b07280c1de84968aff16a403a860a8ab301940ba43c18db20f022a5ca0513361b4427644ab8c5e215a18ac7db0955048e091831489231abc3598490836706cc28045478f120c522a1c3bd08b1139e50289d509cd0c5e31e83168a7b281429e84ae8a8328144d988d9132a207c1854265810e0994131431182920c4229ecab1095102ce0598a048a7711a434d442590be10921d6c3ad08a9131615a84c5067d149e24b83bd1405136642384d88707096c1c1837a88eb231c41b84748a4b0ef420b452389fe0c521bbc38304b60dda285c3c50981109e1628840860f207c4268307086104e601086b50271028623680a0844f0e042138176842730dc5f68213187e089c61b84990ff1063612d818c881731341a3850b0fb10c666b385ca85ff27fc23682d1052a0c6417f42c381c61b94161408584be) (ReplayFast.packedGroup 6 0x4f2033c06100a20d3c50189ff08da0f7414c82d90672096c157816b0a55018602a876907d619744ff8a0308da01440128a0510761b5c1de82d900c21dfc4db806310161824230812b0af61622030c469140627fc02a83eb004a0144502883b00ce0b6412683bd1b1e37845ff8bed03ae126447c87690cba11b468b8d670dae19f46818c77189a13dc3e78625099e02f43c2856f067a1b541c7825d16da177423083b10aa6174c08883bf0572172431c8711064208042d086c3072619bc34d8d6f0f5e109c6a9845100c2045205ecd171a06015463b83eb17fe2fb40eb849911f213dc3e784cf13fe19f43128c4d08d200940288a051076019c6c7824d1bc2359c4fc8b7f0bbe033431c80611aa606bc5b681bb08a9018650189ff00a20b641de86330ed21974236834f088e0a641ee834b0c760cd419c867f02e61f1c03084030b760e0204dc38513fd019e50286d713aa15840da85e30ca100964ff8519140601444ff805507d60b641a2865d0ed211b437180250c92018c3fb86a5025616544b687e6804b27fc501805507d60144012809b00ce11b416c86e311ae2ffc5f681d7093223e46e8865d066e11a46a98d67068a363c33e8d0318ee13dc3e7862510a61aa408189ff140601541f5805108da0b6437187690cba0d1405e8785118e1324389857b0b8902f602884b500aa27fc46b8a030ed219741a280bf017a039c16482c1010e1e2427540bd96da009402889ff0136235c501815d017a11b416c86e3078a378423382d302e1040e08187850e2615ec3c884ff0645040e5ff8bed03ae126447c84f70f9e280c1e28d171a0627e45bf80cd0b920c042d086c302061a6c08b8d6e8137026c4ff406780a226941a28a0313fe0b6402a83eb0cba1da431981ad0efe018c03387f702561c540bc85d5021604620d6c7e713fe280c02a805111ae1da432e8345096a06b407382c10f1202fc164808709d506b602889ff11ae280c24283c505b2119c6f0846d00aa0fac37182d30ed219741a284b516da228c0b8419997da2ffc1d8417180a200946b3833708d2354c681805513fe19f463b83eb17fe2fb40eb849911f213dc3e7862510a62dfc06683010b42363c36183a90a8a280c16c89f906fe177c27c8c4d0cba345c0dd85050fa6184c10b8223035a37cc2ff82450a2611446958d2d08e61bfc3818329079e07e43568083024a074a012c0550b0227fc012809b00a104ee3c48040822f13e44ff87af1a5634b41968331030e1bfc1e784df01060104137829e8137026c50140af8b36280c16c83430b09009601289d505e10096012805513fe01443f38a0307a21944042c59b14060d0c001807b0cda008c367402594060f440cc8025134a1da41f5865d00a220d44ff82d91152045c1ab83ed0276159c44c805113fe0b641c589d3139a26943b483eb0cba20d414d885510ba01fc43c84910d0a186c1ab894b07da00f4445857b012202bc3ef8084827722a44ff82d90ed2197402888350f3a118421e803d0b661dc404241178c66078408c8084804b01441a08343033201544ff8a0302e201441b582d90716045c4fc81b108da27fc01889f909f2280c1e88459004a0244067813b04cd06c650183d102e604840de41178cba1b5c328854d0ac21b6c2f1811683330cdc0284169888205a20cbc217035a088a028ca0313fe014416c838b06e105a6338822280a30144501410388ae128c21182230476184c30f8def0e16170a028c051140a0f1426884c0817319a435e405180a201544ea876902050146501805500a228141e884f902d202e416789fe82d305a44fc4051817227fc16886d713aa266c32283bd014a069420f805513f2099c028808304ad01464ea865d05e601442a640b98172280a0b8c65d03ed05a63b485e1079a0cf205cc0b9140a13e41e881c0817302e44ff82d913aa266c36b80550b0227fc3b4864f13f219140b489ff03621fb20b4c38b0dfe20ba09dc1870dfd02e602a83eb17fe05c428089d51a2e02e46a989ff0cfa340c63b8bed09321da42c0864f040a1cd408880fd0f9e1a5c0ca85c906020aa41f0813b026604f64ea82d31ba2378423487e9046a151422081db086a184c3ae88011ace35ba09dc05513aa02e432885e30a9a1b5c32e86db0ac2045e41386d713aa223c31985530f0e1da432e899b062a22ec2d583c10c561a243428687129625343a582b9111609dc3d6813d02f20f6c08b413593aa040a05cc0b90a3227fa05cca0313fe02e401d844682071b5c24d86988173280c05c810305e902e615180550ca204d41de89ff08da0a643b4865d072e0b6445584470c761cec37185970b6600f405c877102f104d6501813509aa281209ac0550dae27543288a03104e15842f184d50369040e4ff89d503d103ae36b84e7132e19442b085e3114e216206ac2a908f61eba05fc8c91176057205cc19111410216138889902d223b42ce860480d710bc475405580aa14644ff40678c661da4075405580aa02144ff8a0305b201aa02ac9ff00ce0fac3bf808514060f44250819700f6018c32e805514060544115820a80ab207c4db8054810b02140338a05136e266c3c7881f07ae27fc03383eb00c6197450182d902ba23242ca86a508c211b2013c81f0c12018c32e8475118e0b7c15f8026810b019c50289d50a9501ee50182d90875)) (q (ReplayFast.packedGroup 6 0x1c1425e406993fe229c456802f17da075c0758bff12021264311827500d237440428a05095212bc3bd84e9132630dc11880cd0b7e046c4568085114e12a427484af00d227fc0818108823731341a3858b045a08dc29785e10bc6179432e810913f22dfc13e8b6d04a2090412485df1bc20ebc63b875f044214d43bb878705a62dfc5ff89f90bbe001c1d785190c5e141c0d083e10c5a1a8411a85450882088c21a86130c8e1d72085c0d90cbd04261eb8038820709040b8408580d213444ff83c50a320bc40c380850bad01a64ff82d9114e22b429e85e30bca01a408488ad114e14f42f185e500d217844fc89ff07160b641eb8467020605d40bf8187097e088410587eb03a504261e8846707a217844fc838b030e12fc11082790fd617e401880a8820722b4453853d0266178c2f283d70bc203ac00e80691136227c3d58165026e21cc43481090d1e1d9c3b68102821307bc27e85f103d9040e3bf865d00c616541f186a512a21032075c9ff0b05037e28a88ca819b12645ff8bed0bc227e45bf8b6d0bbe087a034c99500d102e62a480cc815322ac139817f0a9e19b203ccd5308d2090a01cc5e113f20e2c2c7803880cb05dc2dd404789b221ca01cc66b07f60752017c9ff08ee019401783d703d500be4fb801d120601944ff838b0072011c0c48079140a220427489d5103608644fb890300ca27fc1c5803900f2281402386e1031200bc043836303ea046c0bb8077049600ec054404780ca27dc4ff838b0072007423b890300f228144ea804713f21e142f0881b047215e42f683d7094e13a43d98880811300741f8824e80cb27dc4ff823900ca08bc04483850b09019602389f9005e16d4119804713f21e142f086af1182037c05c8079140a275411c80eb01be011c4fc82330ade1e140ac86670ae61d4403240eb93fe03ac3ed8717111903ae4fc856f11821a343fe8167024d037e11c848b11a5020637483f880f308cc02389f90f0a1784017823902660cec35783d10b6a01e42b788c10f0a1784040856f0cce15cc3a88064810304a436088a90ea205543ab40798916234a01ac10f049600d41b181e0808f011c11c89f713fe0b541738584808f27dc00e83bd13ee08e41b4802513ee0da4125818500e200d44818764805f10cc0a18a05106227dc4ea823901be03ac125807912122654112887910fa21fc2dd802f11760c544ff890308ee0e2c01d82f906a602042fd88950596011c431819309520c2c0bc82c507ae157c08140df93ee042411c80df13ee0b541dc4109803a27dc12581f7040a01c4173876506d200d2040c7ed13fd00be4fb8a0500f2092c4ca88311212089443f85bb020a00bc4ff822f08ee0e2c01d82cf01020de417183b900e20e7203cc9f70472092c03e8387006a01d40d58105051a042c12d83d302e60a2c469807906c613ec08484dd039103ae50289f713aa0154075420593ee08c412583bd047227fc16a8799040a0a12123c10f0de9050e1238143028e0bb2123c9ff08ee101c11cc2d913fd08ce11982d913fd08ce39789fe844b224c1c6421791c62812102c9f701b2035c27d84db110507de48189f6812b11bc08780950b7907c627488cc831709041fa83f7051e062c3f2817283c311f40e484e9031212a20eec9ff071605cc30580310121076e40f879083ab11b414e41d3806217e20e6c2410e5506f64aa89f90ade1e1446d877283770904054418f89a22fb461b826117fe1fd40b584990552086c1d286a70fa904ce50189f700aa07341a083430c4204cc4fc83c509a206f42b781bb031e09040e98341068618841e2848b083227fa0e9c65d0d3e049426982ed0aaa09844ff838b08da00c447a41cd878a13440c785d6837b27dc17041bb82661e144fc413393ee04cc1a08343093a188450141b5837e145a0d8c4f90dfd06b63bf85eb0a35066e02887d882a3015461b849d16fa11c40e38531068e3134120822d0b1608e437940138b7e16da007c15113fe004c00783d300f5065e50286e1136e209c4ea853c82e30944347416b836e2ffc24c827e827b13a44cd81cc826b05d42ed856a825725444a5819a823330dc23881c70de616fc5ff8bed09321fd418b40478f32190c023411793961db4347411580ee035c26b41118dfa0282085c38709ad040e2f388d281fb197402d406f8a92114439c80cc80db01b403740cd8bfe187c33081968183134428540bd901e124a052c2d30c25026e3db8067840211ec28740618a6e17cc2fa405197fe09b2012ca0313fe1d3c040857c803b27fc28c801d05aa280c4ff82d90136161200ec9ff140611b40288025140a20ec02a86d707d619743b4801d136e018c405812b05b2148200eca0313fe018402a83eb17fe2fb40eb849911f213dc0338d671a0619f463b87cf0c4a11a46a98853014a0b646c78dd10cba11b40288025140a20ec37180bd0f0a0b343898791076226cc088801c817b01846e88d671a0601544ff867d18ee0fac5ff8bed03ae126447c84f70f9e189423480671aa6214c0528d8f0d520094502899b0cba345c028883b0dae280c5bf80cd017e17240d785a10d8600742188813096221e443d887d13a2272c34d82b706b635ba00ecd031bc20b4c00e40a59aa601541f58bff17da075c24c88f90ed200945028c77026a029407e8b6d0e6a0ccc0608207065e) (ReplayFast.packedGroup 6 0x12e4fc878502250116381847c807f212c5ff8c7707621932014cbed17fe2db41a4402383460172002c6e10efe1d5a000c9f70002121c27c83d100520e8c32e804f003a061c268890d103a0014022803f04e6012c06780d70045013e000802913ee1cdc4ff403f8242019410182268053000419d89f7003a04cc01480e71bc2000420d8d5318ee0f4424789f916da13444fb8187103a121c15685a70cba13e41ae80051b1e17742ec83471ace11a45be8bed036e11c43088c370b7e1f3c163816b0a5e214c5ff84990602168436183a913f21464680818f1ade1a6c3e980b9048a144c1078027189900a600089f709a2061c40e813313f21e1432e82c10346008e4ff838b05fd001609989f713aa0da415881a305fd000604c800513f204cc20d89f7000227fc5ff8b7d18ee007461b82d907160dc425288c70cba340c6c780af17da1fd40b58d5308d2359c5ff8b7d02721bcc61b85bf0b6e214c3e783010b421b0c1d4849913f215bc3c2881f13ee098423686e301160564166821b0c320a0c6f0806e801b2ffc3fa8499186e086c3e4871500c6181a002c9f7003a061c0354001813227dc27c8133000627540c3865d000204841e88005001a08844ff82d9071611cc193400d8a3e1d0c0fc40058cba27544fb89f90866024c460856f0cee0d44043848b12aa27fc055855d03ea023c1c584b7033a0d8a000c9ff000a27dc0c38273001a05cc00083d109f210dc26684c30cba000c16c838b08ce0dec464828900461f742f7803d0bf222f4219808301560f6406180f080470e2c099865d13aa000c16280fd11d20b6c4fc81b1117a12da006c071023a0f1c2814005830e13e41e8835d13ee05ec099801d030e27540068023000a23a44fc806a801b02644fb801d0266275400189ff00620da425282eb002205ec006865d030e0f4401484c7012615c401f822111ba0b1407e875705b606c424a85f90f12013c06d80b509e20eac0ee406f9aa6345c28287d300dd02660c384f907a20d7407f872706860eea049c9f90f0a27542f0856709ea02043758750811727e423a836e8107020c24589ff1031020e4fc8083063e05340a482ec810719743dc40598cba1ee2020c9ff072a0c9a01cc8bf050500a62458418800717840014005862a0b12001c0410e8e1cfc453889f0052000c002848f034a0adc3e083d5026d000e02080390bca000c3f34029808227e400e803909a209842f2826700b20114001802901810166268826113f2099c1e2818906c605dc0328083011627e41d1863700b1022e00184f90565000e00182c480d70f144ff806b13fe11b41c582d909a20f1414a8091087a00c404680990806041c13982e706f901ae1c5810b09a209841b1826700ca17e4018805989f210da01cc9f9007201641c589fe80b3042c4ff403980720e2c4ff403993f217940208a05058a1b8400e812f0312229c456889b113e00e4045806b103a1bfc27484ff043203dc0af816510aa095402c406b93f201ac01c802f1156229c02081890bca1ccc3a3801d140a0b14045822106c608c444d817704ce06442dd81150bf221fc124803d01261ec43d385cd12ce2172049c5d50d021a1c0b08479037204f4476829b0cb627fc21482d9017610f2045c221077a010400e83630462179450282c5000206242b6807d09ca01d40bb826709ae01940b985550b760d7c1b2824900be0504332845c807317940208a05058a229c455889f0152259c4b080390f7e011a01cc0a909d201ac04583bd012628a401c89fe815301ac00f844b114a0c340178499008227e400e8dd10bbe2dfc5b6874d18ee084c5f681d7036e184410e87cf068e30dc39a8a050dc231342a8873d0a6a179422182370a5e04bc45388ad010a37840d283bd0702345c31787b70a72022c210848917fe141c058862d09ca1fa46a9823501be14543ae83ef1ace02a2058c8ad114e010409785e5010a022c03583bd012628a401c89fe815301e42e1408b80d6007c04580a113fd024e4fc85e500822814162806b0f76007c1c08221077a007411881891156227c46f842101e615c405484f3054a024c05089fe815327e40e78631073e033a042ca0504fa1b72035c041140a179418a82c480d30b145024041808227fa014c36906d600a42fc406583062192020c38b0bc227e4042810b0bca178c11083bd114e22b4235846d046201ac1288241049203344568069010a28144db85e113f2178c2f288a708d601ac120825108da02a41c5810b077a13fc14a828f008222b40348085140a26dc2f089f90bc61794453846b052a0a6414d806b0716042c27f889b09d206a442e86ff10fe0192020c3fb053a099c35f83b901620102066c401014210ac1cf86df01631e2432e876080d708c4054838b0bc227e40348085140a042c1de84ff115a163c05880390222037406d856309b60a54332806b02ed02a61c585e113f2021408585e50bc60ef445388ad113601dc514846b007207c40504085878a01a4054808512e212fc26840a9871604cc2f089f9021601a427f88ad08da134432e8039065609440b8818702761d7a042c2d90cba22ac03485e30bca17844fc83d108e60e2c27f8467010a02a401885f901ba153c33682c30c5212f4092818704421bda042c5e113f217942f1837b03820e7c1d381e3062a19b40c387030c52))) (q (q (ReplayFast.packedGroup 6 0x98c37f887d010e13fc4374023903a093c0bb8a29048216ec01180b7039d02a650189ff05b211b41de84ba813f028c6b780788083126461b8c77027a086a01ec9f70196280c118813113fe0b640ef80b9071611b41de8197189a0fac32e849917da30dc5ff848509020664020821b18ee090423e845900fe01c4114862104c61804043803d013e10cc5b68b910d8a2dfc3c285c101fe0324092813506f607e405480f681d72fb40eb8bff093223e40cc80e281ab14644ff40a39a060aa2000c0d50146144c181824502e20002001c9f70006280a033c0670c5d032e4fb81311406000c09740bb9ace35bc4678108816706240c085768037007c00d8295014100ae147829b13ee280c01583b9026202e40d981e1015603841d080eb10fe0e2c0be80bb0b7605cc099810105fd017e08383c9082d016e0cd80cb00b61474059402b93ee017c015412b901a04aa08dc62706020eb2023c11b008d023e08d808e83c3046c13d40cd82360332041c11b010500e608d80388117046c04541978236065a08bc11b022d020608d8080800b046c0024035823600d2089c11b0225044608d8110804f046c01341df82360c5450241db8236198a0ecc11b08a902ce08d80b283ab046c2a040cb8236032a0e9c11b060e28120e6c11b09d9017e08d805e8207046c08140ff823603fa07ec11b01f903de08d80f68157046c0554139823604e2079c11b01e5038608d80e08393046c25941c182360c2a0dcc11b10a22812078c11b01e103ae08d80ea836b046c36541b3823621220d8c11b076906ae08d85e881cf046c073412f823604ba0d4c11b0d55068608d887681b7046c06d4069823601a206cc11b01b1033e08d80ce833b046c30a40c38236030a060c11b0181066e08d82a68177046c05d418f82361ae205cc11b0171063608d86c68317046c25c4187823612ba05ac11b016902c608d80b0815f046c0574131823604c20bcc11b095102a608d80a88297133c6b3814b02f1039622880e482ff354c0d7816882f3359c32540e3986e31341a380e282eb0e6c4fb415597da06dc61b8c4d068e07342c5819a823f30dc154811f0f5d03962628154818f1f4c2a4844f0001016e06380e50bc6016a0a5cc370c9a172404d84cb029505c6232861282df0a54216840282db30dc100836d0a1d03e607c840c82870d8420b819f10c101b66a9801d186e345c6b38dd108d22ffc4aa865d04121dcc15b8b7f0efe1bcc6268531022a0d1c2c585c9040e1ebc2d08d6f100208d4052805d00f2050c036845082d7280c23785bd0aca102422f40478d7209ec45d83a1008e22bc421808e814b374422b84a3014a000208fc11f075d00fe24c803e82d311a43f14167835e0c12030c1490ef201820a4cd6702910596087824b05561952036c0510e79015e036805682bf11a418240999aa60262096c9f90cba10cc096843e82b31b0c1c9810882ab35bc29d414d94060b642c2414b8402192a0a4c4690a6d050e0178d8e828311b416c84ba821337446f082d3021104f65f683b0822b31340ef40e38b161f6424c848c81bb2fb40eb890109322ffc1d881bf0815033606680cf0951013e4aa811514061f041de846d0236150413d80bb026204cc027865d01ca04c406380e301ba1e2405d843f07be15c40ec404f8326013a08ac083022903ee35480fa8213151408440fb8a8a03ea084c653000103ee32b800081f305bc0b68774804300844fb40018002042422040f581f203d407d88c90b1101ae1d3806a809f013c4fb413b896e27da02ac055031504d63a8813481030204502406180c218e209cc181042d04ce2688563140902ae0558452825f01543288a0481ab0354197409b813618ba085c055121502161c5807d0319011e3e086b904f603840858287010a1f6c0234129877a125c4ff4127986e06d2090cbff076e06ca000c00104450476464889d06e5015602a89f6803b00744fb4001886a000411d411b80021f9a041c083140900e601c8a04822f076c5024005800a281208ac00105e1044e4db8a048223045c5024027804e2812085c69d140904260008422820710c450240ff8aae281207ec88d140903de2568a0481e7182450240e181c22812078c81f140903ae30e8a0481cf1aec50240dd8cf6281206dc2b5140903661608a04819f26a450240cd931e2812061c993140903064d78a0481771bac50240b9904e281205ac9cb140902c64e88a04815f2a6c50240ab91ce2812054c6e9140902663d7805c812708f43d2850107d5023e50286eb105a204a045c5150b221a84400845709460b4c0b44083940600e640f89f70116020c170865d0f0a25542b7826902b200e2041c9ff08da026432e89f9000227dc02a890b0116024c40f8083071621444d9854101c20e8443c82b70e82158c1de808f051e0eca04cc2e113ed022e4ff80010106024c40f808b13ee057423688c913660f2c29683550d0608ac11489b30cba1f042188281026e21e404382b70efe13aa045c81f13ee1d243a082e113fe0574464808b12aa18d4218409385b227fa047c86b02fa2102041c7530e8a280c045895513fe207c041408b92aa15ec17089f6810727dc4ea8a0305b21d4c3a2815d11921f0445c846d04e2150c0a581e480030004501406f85361ca2035c39f0ded01766b384690f51013e06b80d90539) (ReplayFast.packedGroup 6 0x37446f0806f13fe01a41a38003003a27dc626844517da075c0e3853105c224042c5822d0b9e0f0c0c082d3077a08c416c807b08ce05040ae8153090a14fc6a98037060205545bf8b7d073e032438186b680df01a40148067003a2fb40eb81c70a6211a463b884b0f9e045400987fb009e05640b489ff0136149c5ff8040808f00746e8802b05a6354c023406d8b72039a034c01d186d019e68b80638a3227fa030c00313ee164c19c862080b7005c2848722809f359c030404b860200da023c301006d010e4fb8241030211f201bc02902be05a407d401980520062017c0290552180c228859103aa0292015c9f7048d0086001802b14061974031802113fd00ae50183bd092e27fa014cd8f0005008e1a689f6804327dc23680f105b2044c0ae86e301e603d4288401980ba0754052401593ee122416c8049062216a2008c9f700220054174853e800b2dfc3794003940600bc4fb802b0046374400180cb186e0fac5ff820917da075c24c88f90b7e04c40108d5313fe340c11f8469000a27dc4ff813100520e2c50182d907d6197433b87850046006c23683bd021612ec245856f0d4600640bb803711e9001663b803f000a1f3c29781af0552059c1d68235021220046b38d6e805327dc06583eb093227e42ef8b7f0052280c01189ff0036340c0108d53000602e45ff81310086011c05180050302042c1ff8d170b921ebc00b871f049e028443e876509d201ba023c9f708d227fc681823f07d6032c5bf81190c4a00846a9849913f2177c01481af02be00ac0118dd1075a08d408488011ace35ba002c65d0009010e4fb89ff1a0608fc1f580cb16fe046431280211aa612644fc85df068e00a40d7815f0056008c6e880030cba2fb461b8bff026209043488c77189a010415483ad046a042406f8b6d041d00160028040800f08240eb88f90b7e1f3c29a8c4d058e14bc003806707c205a40ac40218042008c501801b13fd00864fb8b6d07d62ffc0658c37001608245f681d7093223e42df804316fe046411b89f90bbe0d1c014852f070e00ac0118dd100061974098802118ee00140208c4d0a6a001c03383e102d208d4283862d0175010e4fb8387019601f4001865d02621e1433b80b30086171c3b240438046280c00d89fe8057020c00180b907d604c402189f7019630dc1f58bff04122fb40eb849911f216fc0418c770f9e197401f81310172016c0208535058e14bc01180031406359c0dc846903c202ac02380e1074227fc68182dd0fb619cc3a8806910fe21e41c584ef009e04cc1de85bb076619642fa8603005601b2021c9f9025a06f404080e101fa1d440ce8792807b020c63b8b6d0a0d008e09881b113fe27dc501846d0046032c0cb8347186e0fac5ff820917da075c24c88f90b7e31342c5822d1a0600f409c8181030627e45bf817518ee00fc0208b6d0bbe0654277820f02da13140b480df1aa60f740258072807b280c16c85190196065c68183eb186e345c01e80dd0b9100f64fb8d030196065c1a38c3707d62ffc1048bed03ae126447c85bf189a162c1168d17099e280c236809700860e2c04f8201004600f468184510c8d027e4fb881d0cba005c391861906c6068c356835902c20bda021c9f71a06280c23680230196065c1a38c3707d62ffc1048bed03ae126447c85bf189a162c11684e507ea354c21e8043065a0c6c68b803d08a203742e4832f0236037a021c9f707ea025c501846d0716010c1ff83eb019630dc0cb80dd09ca354c26d84e11a06008c1a38bff04122fb40eb849911f216fc626858b045a280c68b85c9007a0cbc08d83bd01be1144076809f0cca12ea04fc9f7049208540bb8193029e0c6201eca03077a00f425d409793ee340c501846d00460ef40658197068e30dc1f58bff04122fb40eb849911f216fc626858b045a0c340d2842d052a345c267809709ca354c3f982d9087a023421080dd0b921ebc1d680df007a114204bcd0301960d1c61b83eb17fe08245f681d7093223e42df8c4d0b1608b450181a51a2e133c234830d08da0ef40b78107012e280c4fb846d07ba0b6417d8084812f354c3f980dd0b921ebc6b381690b9501e627982a4804727dc0658a03004601f42728079048206041e181cb07e627fc1ee863b05b2021417d824e80f3008c4ff851900e727dc50189ff072e0b6439d846d07ba13941de8073012e05bc083808480e727dc50189ff08da04c400182d905320e5c021873b07ba032c27283bd032e02e41f5836300ca096c042887f014e01e403d84bb02ae12140ad81fd00e601d40b9855b0f86104c20782bd03f223c4059407993ee280c4ff846d07ba032c2728299072e0b64021836300ca0e0a025c29100ea05ca011cde10046031c1f58bff019630dc005820917da075c24c88f90b7e065c1a38c4d0b1608b411b80dd08d2359c6a9852f10a60ea41808168804727dc6a980cb032e0d1c62683eb09322fb461b8bff1a06008c09c818113f22dfc63b803f16da177c003811f0a0e14546b380788047280c4ff846d077a0b64011803d0975008e1f580cb032e03ac6b38d53013e27dc501813113fe000c06a88bb01720e2c6818d170196065c1f5865d08a20cb4198830d002e0c24054848b090a012c118802313ee08c4242830d002e0d8c198832d13fe136c22684fb0492085412c813b0e3e)) (q (ReplayFast.packedGroup 6 0x4dc24f88c90059006600e80670052018c02087b7065e046c3618018803f00a4034834700c627dc00680150efe313400289f90bbe2dfc00781e11ba2001c6a98c7717fe08242808013001216fc3e7830102be1aa4234818f0b0e061c1eb849916da05d410d832f0116141c4ff8bed07220e140b54015805201a4006800f0002007c0028dd1000e354c63b8bff0412140400980090b7e1f3c180815f0d5200a424c8bff1aa600541d686c30031007e28681e10f82063c0cd81cd0c8216c406680c3116e19740f3401580c601a463b832f02ea086a000c069005200346e880071aa631dc5ff82090002140400980090b7e1f3c180815f0d5200a403389ff1a061c7c2e487af075a1b0c00c400580d2018c4fb8029003a019c006895503c21f046e880071aa631dc5ff82090002140400980090b7e1f3c180815f0d5211a40c788c70ade0b942d787ff004227fc681871f06a60e2c2e482fd0f5e00ec045804108a10006034801d005227dc033800d17fe082400480071aa631dc6e881910002035c07489f916fa10e43798c4d0126004c3e7830116da057c2d286a90f6e046c361815912aa19746818713005d00060038d53001a009c43f8053031e00143e081e102060cfc46480d10f12034c2b889f7003a27e40f08d6700ee007c0078469031e27fc1c5865d006a0002002c06300d200a40038d53001231dc006802710fe00143e7830102d2359c2348bff0016173c33a8158800b01a45ff82090a6216fc00a8004804f27dc0348203001a2ffc00582090012001c6a98c771ba200e42dd808713f22df446386f3034216fc6f082d3004d00e604e89f6804f1f3c00dc5cf0095003629389fe801300345bf8129001e01a400487850ade31dc280865d022a09740cd8015022203e200ac8c700d900360348c77001a006c4fb800d0226066c09f8015001e2e4c5c8869305de03bc4414015803a31dc00a401b822a1bcc09f401596da0482006c0370041001e00680071405003600e8069005631dc006804702290036501800f003a0d1c4fb80690336044c63b872100562fb40c781cd109a127c2dc8b6d07c9001e4fb800313fe0b6402f800f000e003416c817b009e074c047400d810a0ddc43f88c90035001e0338069003a018c01489f7000e27e44ff800d17fe0a642368d6708d231dc0158bed03ae071c2218b7f002a071429786750ff608c403e83870442196c10880ad00720104317816902b100364fb800300be0b6403a818f009209ac0428377028621fc46487c3063a036c439808709fe048a003c007004e27fa003c00d0ade001a013c00300be15fc4fb846d07b9006e0c78102801b017c4ff400796fa001c4ff89f7077a11b416c807d070e003412d80310ad21c343c280d8801b000c0f4400793fe00744fb8347005201a45b685dd0bb22a04463802b17da0e1c63b818f05b211b414c858317fe126400380630cba231c0c787c103c225542d780bc800f149400d8027001a04342d38006809f0b640c781e1033a074c0e0404797da212a01ecbed076100e60cd800f0d1d00de1a3806913ee31345f681b70b1604543ec8c7705c20142004c0c1001100064fb801d00ce00a4034834717fe082424c8501027a17440938bed007e0c042d08c770026057c36183a913f2177c5bf82d30aea313402087b7007a0002012c01d13ee092c2fb80770306185a011c9f70076092c1c581630906022200ac34713ee01a423881c7036e16fc3e7822d18ee126417086ed037d003e4ff8069068e27dc0148063003a00846268445002a12641708907001e2ffc5f68d67041200e40eb84690a62378447c858b045a173c0118d5310a600944fc8b7f0bbe055418081690d860ea4063805d065e2db43624025800627dc031856f002a00dc16c838b023a0574010800f05c21d143aa8753030208c423683bd080e1b8c233805902a61c4c166812500aa045c40784ff00d618fa011c00313ee1dbc1c5807d04b600c40dd4015804231dc00a80930f9d00560318029000600744fb8069068e019c16c80251aa6107403e8c770042313422281c508fe0e2c01b80af02ba07a408e80230022359c1a78469035637840a68bed0932212c08a87fb009e011c00e8347000601a44fb801105b210740578037029a19745f681e903520e2c03e8c77031a008462680b1016a010439e8bff002a12241b3882313f22df40b9889108b600c40c58b6d0d7e07cc06783e90a522e4c41083210c1e181c30682d70255011e3db862f0c961b0c1d480c700ba18b4118846d0dc60ef4293814108ce2ffc242806f0bbe0dfc381806502e6011c5bf8b6d0a0d01be1a3806900c62ffc32e8c7713f22df42b78713101e2db40d3404793ee0e2c06286be804b0d1c034802518ee00846268445038a11fc5f6884b022a0c04031801d00d200a40af802118ee2fb44258115006e02bc0b481ab0d8637841d480c700ba0cbc0208bff0a4d009600189f705b211dc203814707161fb41b8807107a6009201bc34700d200846268445006e011c4ff89f70042063c05f810310f2068404381e10f8204dc32e806e808f378409f8bff041214c403985cf008e27fc4838c770a020452039c9f70f9e31dc0a28150806f27dc0c780210cba00dc3e081e113fe02fc0d08103026e021c43c806f877a149c0a082b7082a10442a340378042) (q (ReplayFast.packedGroup 5 0x2140cf80530826103c0fa40139aa603ac0bf88530b921b0c1d481db0a0a02640208d2b065a005c04f810b09b6113402d871f009a094c43e81c3062607ea008c003000201a400e806700c600a44fb818f001e06d4626800700122fb40eb89010b16340c24c800d099e2ffc00582090a62173c4ff865d03aa37842348d67046206240c080cd039205e463b813d008200fc47b88f30182083424687b702961b0c1d481db01ca14146958d2d0e22111c40b87090cfd002600e89f70002000c03189ff08da0b641c5800f000a063c125802b12120b540828565004a00ec0b9802305fa0e34019818910fa05e41a982a110c61092003c01d13ee0004038800702ca0fd411740078012000c4fb806900ce018c014801d0002063c00781b5189a2fb40eb89010b16340c24c800d099e2ffc00582090a62173c0c2807113fe11b416c838b000a07546f084691ace08c42428327008631dc01f813d008208342e4848d02961b0c1d48006801327fc23682d9077a12ea003c1db01ca1414272809e800b000400e89f703aa0ef4118830d085a27fc681890307160b6423682950732024417d843d006201e404683250842199424484850492003c00289f7003a019c0148001000608fc2998499001a133c0a4818f036a2fb40eb890103aa37842348d67033e354c0cc87f301c616842e486c301320ea40634005877200140388044800b000c03389f7000201a400e806300520c344ff8d03047e14cc48181d5077a10b423682d9052a10f404684210912003c24c800d099e05245f681d71202063c0da8c4d0b16071c2df8bff04620bec03c83250cca09240ff838b012200c46f08d6703ba0ee408383c303a231dc01f80411aa6081c0ec4003831a00060008003120e27fa001c9ff000200144fb8003000e19740c78a03077a0b6423680bf00f61b8c0ae82290022044c0d64005803a01a4000800717da075c0e389010b7e2ffc04182d30886378424c8dd114060ef40028d530012006a008c65d006e2dfc5be87850e261ee4166811701920494291400d803a01a45f681d7038e24042df8bff001300f4093400793ee0b84501400580060b6400880610875000650180690052001c6a98c77001a2ffc1048501002600242df87cf0602057c00f89f7000e063c000887d000a13a400a887500fe1fb44ff401580d200a400680150efe37440038d5318ee2ffc1048501002600242df87cf0602057c3548018803f05a40ac400580d200a400f8189001a00543bf8789000200140f087c11ba2001c6a98c7717fe08242808013001216fc3e7830102be1aa400c887d031e0ef400e89f70496043c2de809500ae) (ReplayFast.packedGroup 2 0x280c00083bd092e27fa000c9ff08da0b641de84bb00d2000c031802900ce007400089f7031e001c5ff800b0412003c0da85310932002400685cf13fe11b416c838b1a0600140ea8de108d2359c1188481090a0044009801d13ee08c44ff82d907161214193846d000a0ef427283dd0c7615b4032817302ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a090000800a00010000000040000a00840000000a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a090000800a00010000000040000a00840000000a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a090000800a00010000000040000a00840000000a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 86, 91, 101, 103, 122, 156, 173, 175, 187, 204, 207, 213, 215, 234] 0x40000a090000800a00010000000040000a00840000000a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
