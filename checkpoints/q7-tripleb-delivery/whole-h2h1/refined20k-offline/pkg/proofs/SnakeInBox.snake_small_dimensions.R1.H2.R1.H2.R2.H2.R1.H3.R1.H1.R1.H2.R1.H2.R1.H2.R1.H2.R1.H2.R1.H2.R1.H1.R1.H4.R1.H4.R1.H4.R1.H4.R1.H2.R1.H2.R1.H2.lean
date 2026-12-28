import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc758730c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f82e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d82a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff260)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac678cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128820)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1005f93f0)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc3d802fe)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb956b236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xf05d9256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xff5f725e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd260)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xecdd2254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1328b4)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x110197) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1541a815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x101153) (leaf 0xdd5b3364)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x102169) (leaf 0x1308b0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1942a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x107607262)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x125643274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf15db256)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xffdf825e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181ed)) (.fork (leaf 0x11018f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb7d68236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeedd63aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdd5b324a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12d8aa)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6b056)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x130830)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x106e06262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb9d6c236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf0dda256)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c668cb)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc9d8c240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xff5f73ec)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd1d9c244)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda19416825)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10613f) (leaf 0xb5d64234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xed5d3254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x13a844))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb8d6a236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x85)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149862))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c678c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfedf63ea)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12681c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf7de825a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x129822)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x103e003fe)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x101dfc260)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10760740c)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0x1021e42c839) (leaf 0x125643484))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x17a2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be36c678cb)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd259d338)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x105e04406)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102139) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe75c7250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xa213c2684b)) (.fork (leaf 0x1171a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x264a16cc7e105b21f92283c321063e0cea246c7ab091914161b385018f5620b227cc30306120cfa27ace2b1c7511062208c8489d3110464144e78882320226fc44118fd13762208c7c87570eac5cf44db87562e7226cc3ab1735135e1d58b9889ab0eac5cb43df87be2e42269c3df171d13461ef8b8c899f0f7c5c544cd87be2e221f0c3e116e5132e1f08b7089930f845b744c787c22db2262c3e116d5130e0058b628983101458644bf880a2c2a25ec405161112ee2028b06896f0f6457543eb87d62b6a25ac3eb15b10fce1f98acc884b0fcc56543b1957a10941d88aae8967109455544b1930e1d72257c9870bf912b64c585428957262c280413f931204fa045c9850115129e4148a4f105912963b788ac891f1f0c246c853104d122e30386748913174c2ea89a088ef0d2c29287b90a3911ce079898c88df325c64c846b8ee2264a220cc79000231ea21dc98d008a0bfc02980f28867263c13a86110da5009e4c680ef004e03d2218c88b111a0cf220bcae315ca14b21fbc53f13250f865b3834d16d10f7e5c28613170d0f0e5ba89dd16ed0ebe5d0816b17450eae5c9835117290e2e5a98b5113aa2c9a06bcb3b01ae2cf2005c00b169a2cec59e83a300160ff42028b4d07162bf45868b1f001610141ec8b4d07162d3c5998b35164e2c6c585843115f50e8e58889d316250e2e59e8b3b15e6272457a400b88660eac2028b0f07fa2c041fb8af107d62b841f083a3075e0f0c1ef838b001638e471b8a708017002c53f438b87162a321efc3df152d0f0e1e18aa4875f0ebc55a43a387462b121f0c3e115a50eae20283fd07b20fac1f98b23164a2c445898b0d15fa2bfc5798af515da2b6c566841707620eac5568aaf15522a740e78a9a882f2af455b8ab901be105a219c40507fa0f6459b8b39164e10bc58f8b0d15fe10c65758ae313862b92217cb271622273c5894425884a2a641a48a9a884b0eac54e44178b622632202cb03069e2c121fec3d907ee2bba1ecc3fd080a0f641d883ab157e2b0455c8aad155e2aa454e81cd153510161f98ace87fb0fac56e43f787ee0fcc1f08ad087ef0fac56f43f3958e000c56443eb95aa0d2c56b43e187460f6456143a3875e0e8c55943af87860ebc55143c387be0f0c54a43df87be0f8471b8e3514dd0f860058a7c87bf0e2c54543d987460ec455843a3875e0e8c55043af87860ebc54943c387860f6471a8e3314d90f660058a7a87870e2c54443b187460eac54f43a3875e0e8c54843af875e0ec47198e3114d50ec60058a78875f0e2c54343ab87462a3c1d583af1c5e38b453343af801629d21d5c38b15050e8e1d183ab1c6238bc53443ab801629da1d1ca8507172624540400b930a29ca004c0091432002a1c4c009142e002a1b4c009142a002a1adc0091426002a1acc009140a002a003c00913ea002a002c0051362001a1a8c005135e001a1a7c005135a001a001c0051356001a000c0011352000a1a6c001134e000a1a5c001134a000a1a4c0011346000a1a2c98b130e267219fc989130a266a19ec9871316266219dc9851312265a19cc97b00150cde4ba800a866b25c40054329923a002a193c91b00150c4648c800a861f1e0c003430d8efa001a16cc77b000d0b5e3bc800685ab1ddc00342d18ee6001a167c74f00050b363a6800285971d2c00142bf8e92000a15ec74500150aee3a1800a85731d0400542b78c42001a15ac61f000d0ace30e80068563186c00342af8c32001a156c617000d0a7e30a8006852717ac00142918bd2000a146c557000d0a2e2aa80068513154400342878a9e001a142c54d000d0a0e2a5800685031524003427f8a8e001a13ec51b000509b628c800284c3145c001425d8a2a000a12dc5130005084628780068413143400341f18a16001a0f5c509000d0796283800683c7141400341d389be000a0e8c4db0005073e26b8002839b135400141cb800e134c00241c7800e134400241c5800e133c00241c1800e1334002418b800e132c0024189800e1324002417f8006131c00041778006131400041718006130c0004157800613040004155800612fc0004153800612f40004151801212ec005414f896e00220a6c4b50011052e2598008829312c40044147895a00220a2c4a5001104ee2458008825710cc004411588620022089c42f001103b61b4800881d70afc00240e9857a0012073c2b90009039615b800481c70ad400240e18566001206ec2af0009036e156800481b30a3400040c985160002062c289000102e61438000815f0a1400040a985060022053c2810011029613f8008814709f400440a182ae001204fc155000902760a98004813705440024099829e001204bc14d000902260a58004810305240024073828e0012037c145000901b6054800480d70294002406981460012033c0a10009018e04f800480c3026c002405f8132001202ec0970009016e036800080b301ac000405780d2000202ac0670001014e030800480a3017c002404180b60012017c059000900ae02b800480530154002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x23724bfc97f157512f625e8b4488cf119c6ff49ab88ce37f24d4c4bd168d105e20b8ae692b7256c57b4905920a23921fac20304020cfc14e83f505c9269e0ec89df03b9104e2108413133d243e6ec890f1bb5269609280a103b5268e674830b19d51b9e61186e71849267669d88111a791dd6420877510521e3c19e42cb90520b2c3f0499b8d1a07241a28999800a0cfa4cbcc5f04de31724c8cc311866308c6128c1713e6303a368c6d1131d262e17289b505c1261e09c8727131d147e28f882c930b0a8423a83948f73203440489a08e770a741de83988b4f0a8423183948b0324a43d7454f82d2093412144e1931e14f42aa44c3883a05841f842758c5e18cc19e426f84de09d44c7873b131912fe129823e896f14f42dd442f8c2219b2202c169047d0ff6486854e87c304a412f819487bf190c322833c87b30dcc1fc839487870d2427043ab8c7e18dc19e40d78f721ed419e40d590562954413400b878626141d583df07d62e0c1f084bf096e002c1ec83fd080a2d8c5a88b65162210bc06a8b1316a6160457240d595d62bfc06b8b1316222d4c5a88af315ea03542d3898c81af2c3457d8b0b16422ccc06b8b48896f12dc58d84c307162cba25fc4c3071612fc5998b4b00162d924c2c3af17590f0e5df8bbd130a0f0c5d7498587d62dfc26984db09970ebc5d543eb8996261425e8b4b07d612fc59a498596c212f45a28b3b167a2d7c5a989d716a112f61f58b31165e10bc1f9c3b1162d0fae1d884b716390ec625e8985130e0fac1f9897f0761261e20b8ae8930b256c57c497f92fe263455c84ff156d25fe55b804f1571001e635800718d925f66528005194d25ee65987a119691d766b8875d1add1bb66e7840b1ba1119e3768dfb08ce37e2376c6ed132925d670d83891c39130671180091c4912fe25b8b210982256c1fe8afc896f12fc4ba8417096d25d64ad8afa92e707cc4c74971931e184439386d892df26542ea895d8b1624924adcaf3012a2bd24aacb5116a617842ed834492a72654495892d0f9e17524a8c34f067d25164ca87b710d1250e30386729277239452888de926f36cc1e38db48ab7156c27284e0926b1efc291851c9263184c04a86cf03e524762a7833c863b1f7c52b87e6853f19b414f8670862f0c7418b833e923707240c94919931e07e40f98081027d245e4ca892514ae24aa0fec1fd131d23f61a588fd00ea01c247ec05d00c2075a47bc8df1476239a229c453132923b627c833f118b01142c44899932a257c43f8924912321dc43c833c8fff26342df87ff0b97172c1a243f583fe0804102833f06260fd44cf4869927a21bc49648658ede201242fc9c503b52166100812103b9212e289833f0072034a1fac3f5062a0b92417c7950f360cf2410c3fb06ea0e5240ec3bd077e0cfa40dc0b5016e0cea40bc38507060cea409c2fd060226ec323898c90071f9452287e68fff26342df82810b751fb627c82de8f9b08040fd47cb83e607e404085dd84060cfa2ecc5dd0bbe26822ebc8c1117a22ec45f83450bae17644d047c99b66230c6da47a989f20bfa3d2c8f30f16237a3c3c1d7137e076a3c2c3bf02460e623c1c3bf02460e6a3c0c2d90fc20a8c258477f84e21df60ae82448ef719440cc89e7032517964c7844303e5178e2f185e513411de6291859c8b171f442c547778f120cf23bac7cf0f1220a23b9c55f10651dc62b287d110511bb66fc8dfb12851ba637686e913411d8e33a8a1f0ce51d7642c89928eb31f0c4c94755918a232c4d0474f8ffe264a3a6c88311020cf23a5cbd917d91d26611820718491d1e3b68745900a289c3ff40f781ee26323a1c3730b251d064028a2910051cf64c787330a6e1aac2f44737879a267a395c98d04e203e2392c5f70bd91c7e30688ac8e3b378c1ad8de48e0b36cc6da88cf11a20d1237dc27701f11bde07c898c8db7264c42b854887ef1ccc39b847281e726344e380f2812b02541fb898c8d8b343469046bb9af60d646be46579c0a195a334c46508a1198e4c6827101e5197636d898e8cb7107417d46158c2a383a32bc6151c19192e45e88bb1341191e43289928c3f0db430f45c38b82287c2e1463d8c6223922f4c5e9131d188634c85ec8c3f265424185928bcf25ac2f3461d8ad620b230dc67d0ce9186633e86811341185e6d983c11b69185670483691c1517f630888ac8bf71abc356833c8bd7150c49245e992c2179e30886d08b5b1f2c2d645d58d561aa419e45d38aca16722d8c87f11cd16be31588e88b5b1f2419e45ab8abe216c41545a98d56150a145c28b068916564aa895d1341164e4ca846508a9163e3e886ab0aca14722c6c7c310a620c22c5c7cf0679162617f89fd05f515063c688e0812b02544c785411325161613882448b0711444ca4573858e0b0c19d4559872a0e7404d83bd067d155e3fd82d5100115564c789630da1154e4c7812f03f9154612782408a9f1834336454d869a17d431785ec8a97264c3b687fa8a93200c52488008a8f264c4af87af0ff5150e4438889067914fe4af89948a5f213442a89a0890b12144b7898e8a33202c28c451f907620d44d0451b85b21f9428cc80f0689145e30688890bd9145633b8a350ce1144e07d80fd067d14464f886c48a1f25444a084548a1b1eb43d8833c8a17263c0fe89e303f11426049898f12c6) (ReplayFast.packedGroup 6 0x34124bfccc519b125ee6628cde89bb13744bd497d985230f24bccc29188525d62668c1290cf2ff4609476197fa30621d7c3af17d900b60168bca8e7f2ecc5e5471d805a2f12376cbb31789133e25a89f51aa912d623789f11a8511be00389e91a59001e00389dd1a2d001e00389d71a0d001e003899719e1001e003897d19b5001e23784b5099e001c647446f88de331a25ac6ed096a275462a46ed8c42274c61f462189aa273c61544d5899a272460a44cd899a26dc5ff44cd875e25fc5f743af869213545ed4349805a13345e3402d898a0ebc5da400f801e00341a480490ae600b22ffc6890386266a2a2c63510e60d3430685f90c41140e39f85fe8947219c3b0449f92f21512243c9790a05050e24381428857128c21543d5893e0f521b0c49f06c1087e24f821e811b127c04643b187622822212c3b1168210944ba8b58898b0ec4262871d1685119e376846694071bb450149fb93f6280a536cdb11b8129ae6d78dc094d336c46df4a679b5e36fa52bcd911b4129466c88d9e949f357c2744a4d9a72353a525cd371a9d291669c8d4c947734dc6a64a379a1a348a518cce519f528b66738cfa9457339c67e4a2589b23342220cc490881287662584409433308461a4a17983e30d250acc21186d284e5fa8c08941f2fdc605400b80162f9a506c00b17c928265a084c4876328241d88b1894132c5459644c19c26130226dce110981134e7098e168997384470b40b381662f3a259c0b31799002e059800b17a10fae2598bb68167282426584db09a602cc1f58b80941312cc5dd4a0589662ee2260ce1509811856703861488cf37dc2334a039bea119a4d5cdf3135527f66f889aa8ddb373437649fb9b961bb24adcdc912b5250e6e3895a8ebb37144a144e99ada13a2273cd6b09cd1aee6b486bb0eba35d235dc6bb1b0127d669f89f19a5227a668989dd9a06275e676899799ae25f62378cc289b3325426c44d79926135a268cc9109a125ee64684ce88df001c4bd897d191611bc64d497d92fa32a24bdc97b196d110662d8440898f316426344bb98ae12ea26ecc530969001e4ea84dd000e31444cb8c60800f001c63749d59876274e61389cf982227265fd89b797d625fe5eb84d5978613361d78bb0898b2d5c21243af92ea0ebc26a84cd16f22d5426243af875e2e924bacb3f0e3b2c5459444179552105a27acaa7082d130627a84c112ea3882260c4c11c5113d627a871d12ea387a38ec4c11c4d1bb638e8de10dda375a38ec71d1bd5256e4ad8ddf0dda37524adc71d1bd1250e4a18ddd0dda374a4a1c71d1bcd13a6274875d1af113a635d8d8489cf139c3ae8d7689cf1aec6c144df89be1d746b944df8d7635fa26cc4d909be11bc65144df92fa32c226cc97b197d135e26b84d908de328226cc97d195d135e4bd8cbc89a3134426b846f193d135e4be8cac89a325ec65d44cf899e13442378c9c89a325f465544cf92f632e2220c441099e265c63444cf800e31da263c4e9098e265c63344c7800e31d225dc4e70976265c63244bb800e31ca25ac4df096a265c63144b5800e31c2259c4b309b202cc5be84d089670ebc5d44425884a135c26784c716f510961d78ba6882f12ec4ad8417096a1094259897e926b21f42fc869f0bd9191e6b28d63107d0d9e32383671319160623284790b011f2e3e5898e80e30d2c04980708ed7093409381da8ea300043c9876b0ea1246e0b484be90d319ec4a14117869a0dc408e811690bf0d2c056809300e11f361a589348ef30804090885f10b1156e1a4855a8e4b00ec48d45d9869a1c922ebc869132904be4c7812f0f990dbe45d88bd0bb2175a147c001052e0dbc147458f869a05bc09b8116876f158c3bc43b58696163a0f9c98f076a0edc0f9443384d610ca13cc26f04f1262612782448a2f0d3428b44778afa1a6c23b40f9931a014401480f88b4b167c51185a492ef20a45188830923f08fc4f482408333065c4ec819888a311444ca40f381e603da2abc557132502ae1a780aa88ab11544ca444d889a265236cc6d9131d1b5636a898e8daf1b5c4c746d38da6263a254c0010ea10d6e1ad891e86d30da44bb4389871212a23fec7fd132520164028992895b0254256413f8c2604fa09ec613131204f24d4c001051d21ae1ac886a93070d3408b462386a2188a4c0c34b00e124ae1a4802c85830014160415986a2056221ac35b0869019600180648bdb0d342f641f783ee263a0fcc1f9131d07d60fa898e83f707ec4c7492987122602400c80113251fee3fd8992924f24ac4ca40098012260a492c9251329171649689948b8324a44ca45bf924e2652078c0f1131903be077898c889f113c4ca45bd8b8226322a4c549132514761a5851c8b7717144c644c98b76263225ec5bd131912e62df898c87e7002425c40b3899202cc5ad838b16a22d4c5ae85d1131a2cf45a08b2b07e62c4405f8b1287472c442bd8b12816726a425e8b3d16760e8c25e8b3b135202cc1f98b2d162a12ec4ad8417096a10944bf84b3154e26dc55443a3964e2cac1d183f281672c440598b12938b09ac12349c3907a15ac25349c1932a25843538916937f1c3429585a0936b209c525882c811714b404549b397a61a0c5ea437786ee0cea07ac0f51319122e33d848a853f145414f867f068926c6029833e935f24344d6c8e5149a))) (q (q (ReplayFast.packedGroup 6 0xb143f64b75808a03da5b9c0030689271e3b684a883ef263c0fd89c703ed2dc6026898c96df097c0ea4b6d8ad62dae420882896d3047c1ca4b63904e0b3c5b14b67921a2ba25b2c79f16c71e742fd4ae98f1a2ba2432c85310c91e2619e85430eda1e242544b6190de257c497405f88e6017c0774b5f97a62f540e181c9067d172e2e485ca812f065404b819692a726544b0895296bb21044154b5b83aa02640ec4b5985360b9207fc0ff0202267a5abc3bd16ab0a741c94b4f824e2d3601a8167032917ae4ca89610bd50f6623283d888af119422b4b03907e0d9c4184adf9b76250c4fe4a9d92822baa3f4c7e90fc5243e4878ade949f243c54e46478c8e293a26fcb030c8e137a3aec90f0eb91aee32386ba940b13d450244dd95561372268caab09a1188627a84170c42310a26bcaab09ad28965558a24896713d425943eb89ea0faa016c41709ea00b2059c4f50165001e20b8aab09ea001c695497589ea105c4ba44d589ea105c26a446f882e2aac27a846e8e3b105c27a871c9697105c27a862118790ebe27a8417075d0d2627a84170691131627a841709890e2e27a84170715133627a8417099a3062509c00b1425283e0058a0e93f7243c4fd4467921e119a501c90f1405256e487895a9287243c4a14a579606295a528cb0314a1139e32384e689d3191c6b084e896932c0c6c64b479606363a2b3c5630ace0cf25a2c13913052d0e135898896831c343df4041832a01040cd417382de05cc19d417b82f205ec19d4b3f8e9230c259cc8eb11e226823ffc98d038213cc3ff42cd8d461a943938611059a0cf453b81d1085d1efe396863b0e051ef63de87bf06792cde01e825f13c9288e41e8a22966b00cc5374b33984608646124b31932a1a9c4b18924923f093c48f4b2f931e258430886d8965b2d4c2e88b50965705d4594c26904850a064c9880f05022002592c26b01620902591c83d0ad220a2590c8750b892c7e1828307133d2c7642988329637080c10088ed163313e41538300810f021404387e0962f20e44144ad195a2264a58ac1271629109623a8424962b00f4204819e961f1a5c34e898f161b09a41224b0b934633da584c9a319e52c1e4878dad15ba29b45018943160b18544fe8657160128f6232878686531b4c51e86d086230c4419488b4941b23cc473400b89ea28340058ad71781002e259800a9607361c4428d8889eb2dd40948b76882f13d401f84169603386426045378ae214dc28e44bd8162059c25e4aff82d22bf620c83f095f726cc5d74af98c0a1a2433a403182ce00c254bc0b1152d2bde4b0887f125d2bd619e83ab15e715d427b83c285af0b5c45a4af18ae215d419e4aef867a1d34307854c897b012401841eb90ea24ba018c0311255073e0f58211097907360e781cd09912bb62de81e509912886510859e8b9b17342e789a095d70a8c511c52b0fc11fa651187e88a6326342e485310b792ba647d85ae95cf1dbc45c4ae5855226a216bc2d711592b8e04f833e95c3257c56a44578906115a554c269155119ee33d834495bf36b45368a9d15bb36ec6de86171b46369a212c08515810ec661186ef18490e2e1d8838b08492b6e6798ad99992337256bcbd303762f5256ac9930a321d142a487670a660d12569c607116a0ad433a47458e8a264a568c80f0a662002567cd971b4d2b3637983449597132c26d46e5885e18443724ac997a61a345ea4ac797f23002159c98f0c0a19d4159865c958b263c30286d9056619d2561c28306892b0609381d4957f119422b4285850a197255ec2750bdd0a3661186f318490a16142827f0fc90a2614682890fc92aee093839a855b1b5c15686d0957302440554ab797a61a245ea4a9987762a622f7c5ef0bd92ad64b1853d09c20ab436b4ab38c22243421786e583d619d236fc6df0dc92ac627e898c955f17b419e4435955e26320dfc1bf08692abe13880ee8dcb1b944d04aad9a663522555cc8705463222554c17504790aae15589a8954f14644004aa584d608f2551c8ef11f22682550c90d085d2a7e6d58dba953b27ec4a1861513fa132c32b84da953724440044a998772267a54bc2530efd2a563718344952709ac4c64a9191f618ac48688e0951f1894314833c951b149428e428b9326263429e88010aae0a2c2de4a8b8a4214724f3c23d13ce0902544c2b7055e1b62543c98d0b9214cc2de4a85932a11a422744c387f6130a541c52b0e2e1672540c641097d29fe4c786110a7a25ac3684a7b8e2229ea293c5c90a4e16824f0c1f713c207e253ec70b14f7189c3814a7987fe049c53c816d032929e61ff8127052e05940ca4a778c7218d419e416582ca0cea53ac269048d29ce538833a826f046c09b898294e3046c0ad898294df0b7c4fc82e28bb318b42ec4a078e1618c4381437790e20dda3a8c8bf11820d120ccc1b7007606621bbc7570ea10dd61ba83769203049c20482a1130a281c1c944a389462402504c03513ad0a6614c89a893eb0a5c19d811d06f627c609a898293d30e041bf833a93cb1024093819313ca06524eec1b3036e0cfa4ebc2a108120b724eac37b10fb118c22b456f8ade147243dc87b10fa0cf23b4c76909510b3e3cf8826859b0b3416788ac93a736546d449cf9b2a369226fcd8b1ace137a4e4cd411aa526de68a8d3093373454695499799de) (ReplayFast.packedGroup 6 0x49c2048394995715f41ef4a939526279a57bc69715ed16363cb858c995315d46434c4f921a0f5c472448d8f2e1232626c20300fe30f250ac99510ea28525f0c167001d295e6278263189902ce52b80b313de2f22059c0b317c127be5e98bd513de2f02653cdb316e636d243dc87b155d0f6609383d8814f075405381d684db09b4149833c883f107c20c88b4994b14f45764ca387f20a5c16e48e98f1a21b448688f311d11d0e3a189949943148c28e4a5393261fec52987fc993f0cfc2ee8c9d810602ae60a806900ba02aa51cc8e71472237264dc9d5130532665d7873f17ba2f7c56b8bc10dd92e7e06b8b9e992f259c0044c958242070c0cd4c938aba1c0a648c24f103608fa27fc90d0cf618ac33c404f89fe013c4c64c8f8c2224344564c8d807e0f0a645c08503a91d6e3ad87e8900b264c28c83450ece20122adc1570ab51ef63de8bf699131ccc2174a158f6e2852643c7c310ae209a2adc2750ab5321661182151849318e3ce879f0ba9302647a890d0b5d286611f89d10485285649e8a4293e7286450a8c23184a306c60789f318192f8e4ea846308a10a1e2cf82870b392d1e1278246948726542df8a430b892c360ba8b0c8b1f047c2c74b1b931a2cec1d1838a94a31e3460444e990a62c6a26fc4e909bd13462748a50897712ec26844b389662f8252bc0b317c5137e5a38a5689b32d1c6ce44cf89be2aac20b84f5099d135e26b8aab09b2334a5bec4d7199d2d2626b8ccc8d771aec5a444e79aba139a2b0c0bf0ac226322bdc0bf0af626322bcc0bf0af226322c4c58916f9314e4488c6295cb00545724bf782ee2fda61fc15702a61e7c5e54bc582e22f125a0c55d16812eae0bb8c5296431ebc61f4b15964226523ffc18b0ffd2ad612f8b1495032ad44c7489d8c762a022b7c2a3113a049c23c83948a4b1a6c292856e826f056c09b4aef82fe2bba1bfc37f17552e7627b8b9c96e70f445b94031816e00c2641c6990bea18b42f643778f6a0dda258c2a309611cfe502873e9903148c1dac53b076931fe41e855f105903d64c6809101e931662058c5898e31e346388c0898fb0d3419d4bad8d2a2eb2628cc51131d0dbe325836f0e2a168263dc26f04d60ca6194898e98f3184c30881fd04d6263a63bc79f0f3a0cf263ac7ab110a27544ca894118e7257c2e240f7931a03dc4e880f0914f263413888a698e3101c200899e98df258c2e04c6d81762602635c56b0e4e1a9c53d47418e82264a634cd5b09cd319e27e866c9257221443f844e8097012c4954c6584a209244cf4c63867a0eac30586930bf131864ca879f18bf10c44924c5d817e1402572c9e915c9316e2018c5987720e72276c299067513ae27584ed05b9315e3d789948bf317e42f648bf90fe2652458c8bf0ece22c262ac2d70689314e0ab87ad0eda2fda628c26b0a15312e4a68928989308440f2867698871d9c5598344987f250461d4c3d849e076261dc697170d30de577833c93ab0de41bd833a90fb21f44ea837906752eb62928bac986b09340ec4aef82e205543498aee8a0320f42804c33817602f419d46478c8e2942615c349075e1d2c56b8bc09853264c4ce4c2797da264c42b8c21907a20b260fc98d01ea26ec37b405d80ba01840ec4c199a8a27865a48d570d75198e0108019131e177404889e08ba3041c2e8898c80db2634026866280d301a403681d8982b018c03581d89827008400c898f04d61f2a50dc5a11436168a33dc67f0cf53046318871117fe1c0a604c7a1163e0b925ffc6a50d460cf255cc021003e00642ee8ab897fb2d4c5a88107165a26324a4c94912512fee3cb8bba97ef22443ab84a8940333a45008cea9393272426f4bef849a076a5f6c7c713251e3e3ce83de8eef1e3c3bb4beb9b26365a453c04d01e10f4e45383d297cf15fc2be874c8993263442d84c897cb190c44188dc97b7216c519c83d106506760ce89b903351b5e4c785350de61b5c51986d497b318dc486888311c92f5e5d9833d0f3a209a545c6950a762a2a5e8c98d04d603d2252c90b09492f3e2b285210d2a2eb25e6c16302ce0cea5e5c90d178f0eac46e4bc58a1a2a32033c1d500ce076a5b5c98f181a1b9c56fcc17185928be6d58ade8adb15b45b5448f891e28bc2c64bc3806e2efe0db819e977b0a744ee4bbb906228bc4134bb988621e742544ab98a262ae22eec2010bb92ede48389110f712ed64c78aed055a0a2a2f3c5e7131d15564c7853b0d5615525d9c7c10f8a0cf25d8c79d0f8220a25d6c7c50a7614725d5c31f052a0b0c5724991986626446068c16847b090c4e6823c97531d4445a4ba78f86215c4da45c38b8626322ebc95f0bad2e9605e892a962f1edc58b462989f618a427283c297470ec4146834497431edc5cfc83d10512e76314855a8e6f36cc6da89370e6d065e129819693ef0b844fb82de97370d9c17d47ed87f21fb21fac3f907e92dce1e7833f119e2dca5ccc353133d2e5e41f882c972b2d1c6cd4b938a520d125c8c3cf067d2e3e2bf857d0679272e07789cb01e12e3604a87fa9717214c3fd4b898d4e2e1e4b1892e970b148c3ab833c97071ca43684b1b86ce215c58d898c946b22dc51a88b0970301140794b7f8e1a14ac2ce43f594de00e41fa4b7d85f60bfc20f846b11592dee41684a710252de634e8941125d2dde01e81948fdb)) (q (ReplayFast.packedGroup 6 0x2fe44334b77881623d45bb4d2d90b61e5c4154d2990fe26ba4bcc9790975345601e8d0c938321fc4e04d1193fe0b6a686c11d1a0b10240ca4b2b823e2caa680c8f310ea237a67fc7290d22281a678c40905b52cfe0938b2a8f5323743cb87a89403280466a4b01932638044b68e02941f33fc5f68d0093bf2fa45f98a0e932330744c84219932a21fc49342158432085419f47df823a27c23ccc7ab107a1f92229c98f181e306c59f444d932a114c2264793873a277c1cc46b397f2284c3a48a170882289451886c5147628140598bf3180a306c6188c45098e2d246708cf71a1634746998d4918d2137c53389fb0c2a2c0432b89fd128636ec6d58b9509b2364c4f088f51a8a32646978bf11a3234146788d088d6301fc4d3429180760c244fb427d85aa34a4148827c895b2e546d5449f8f261e6419e42918522243416b427d84fa33d468a899505aa12b468a890d05ae184416a852b093d12b63ef84ad146a1d9c4c944ad838e07043a888cf07f2343224fc6b10d66127c0e389930ece1eac256427d85aa09f46948d1084fb243446e8cf505aa243416b82910c7e264c3b3827d095134ae31d89ae82db09ac619824082cb05b40b24d1588123452694c9930ece09f23f5c83d0fd5348e4be84dc9a2b345451a876713251fb619f80390fd9345668a85c508ca071c0e08751119e348c15081270725348e68a82d519ea1fa268bc2a11a2d34861358c3313cd345e231839c9a2b1f0c4c94d13807e1672314c5690f3218a2688c90d18ee0a4416b4d0d88c60a841b9839c9a0f02fc5af8bfd185534165fc874918022b7a681c46503b533f6135816904a602c424d8246861f0dcc2328a5485ab0b541878a349627264c3b38a35061e1d123fec9930e9e29643fe44a9867a2ecc25444ad8e8a12b43a74b1198ee2372262c771179507f62ee81fc8747131405fcb1116260e8c05f898c99f7300c60b8ca699eb0b441868a3499e3310467984bb15b133be41c80d712ed33b63d5899295772d246704a5587f62aea13ec27d04c21d3a3c8c78b0f220cf2229ca0b08a51f8e34c869b0679083e27c820f163d1f7e3ef8a550fc51316262838b165a2cf2675c17514e92e163f48b851005238e486886d11c533a613186f91431339e32185ec87fb22cc52488b4839f263427983fd0a2a0cf429c81ce94ff263c3998a7e880b09342024ce5853a1cec4ef839c99bf03ec0838a1a99b7168c2d08a1b007e098c0ca42eb8542275c17582da862f33a418b8cea80a312ec6168c408053014401480f099af09341224b5586da169a25ac83d09692aae30888b88d770934093876b0082066c033809d103a2d5419f44f5823a0e5225ac52b0fd504e62958cd6822f04e408b441794ae1aec27a8aab082e12d46ac44bb94ae12ea267ca57099d137652b84dc898f295c2634a1d94ae2872220ca5708813366231836d0739335e4a087e097b7157c5ed4cd388f21712668c63b0e5a19c2487cda309b236ac4878a6d1b2e293c6c987c91b7532ce4208771196620a2667c24f1431117e22f8388939b126c4e64bc792262f1a5c3c7c3170d2c2e6718b0a886b26340268434999b049c126807d03a9331e4ca87c3124933162ae870d0e0517e643c85f8996304941df839a958f30c44c886e7158d2cae23a81d4911f102c44788850729294e4c9896b0a76294a554c6070d0a19d24e6cb2b139a2aa2159c98f056628a45624ca78e9230b252ec8ad14ba22ba13fc993101e09fc4004acb94ae368c3b08c2d188212ec6648cdd19e6342468c8d2f1a8a278426c8dab14da219c4be84dd12fe265c4cd89c91b32369c5654c898e66184436e4acb9b7a250c23386151596195c4d5875d139f36dc6dc87c91b26273a609cdb31b6a23446534b93927a2d8255cc0b1164a09044c7826f0c2219d233ec67d0d0214ba552c005068921ee03f80d28f8f263c13581f9010225ca3adc9930a32201429a85488c4b08040ed45f781360e722f2cb930a35112603f8ab8888713dc644443990161d6a15cc7510ece22da0fbc15502e218942fb860b10f5037e03581f881b3024460940c5840a07fc4cf406f932601bc3cb848e815f024460f406f9326257c43f84390f8e00040fb898d00de15ac5d0879f0bf624bc49e80ae80df32c44c7826b000203644c987c70892110c43f895f018a02e421c8ccd0f3e331403789bb01be331c0d7836718ba2a9206fc0c5017203644c987c70872110c6588001089221fc4af8ccd0f3e3314037898f04d6333c06280b901b2264c3e38439088632c4000844910fe257c666879f198a01bc4dd890d131e09ac02789e70a9e093462e80df1432215442685e503e6190430980af11ca19b433988b511e20ae43254ccf85fe0d9c62e89e683ef157c613406f931e09ac18183090f96177404881f709f201bc12681da999b20f44c7882912ee15ec4c6826b13cd331e0268663025e1ea2662c50f196a24ba654c79f1951330e3c6883912ed32fe3cf85fa997b19041268a189977263c100813303ed26ee18089bb05f932d634f86a1067932c64c98cb112c61f1c65a879f18c624bc6408430996b32d45d04cb98846013417b4cb784de1c9c2a84cb58ad200044c987c712c632c42ea892f190210c2659c569086132c621c893d015d32be1ae8b98995b183c2f64b178f1a2c5a057c0af01b2) (ReplayFast.packedGroup 6 0x2c45a14df796360e8c54b8b26897f206c25f4d9b9b36295a6fac26b19ad37ce13382469be32dac3a48c2c9bd710dc0ea4de990721e344144d05807a34124d6c3ab1359379e2048b4c9bcb31142634de386da20741f34de1824e340a5eecbdd14210ba617482dc8ef7238452f88dc8387070c3bd4ddf91220eac4724ddd964e2ebc3a580bf156e25526edc163022d2d661818b589bb311e41c94cf38f4236125a2c11b168917fe20486ba8b6317fc5ea44a188120f9a24eccf3163910ae03f84f8843f1bcc369421d932a21fc4d68641097e05462bd8b16814b051c4ca887f04be24346618b170f1a26342bd8a0d0b6223742058641024e01040cd82450b0a2d0c09580a5084e263c214842b14862bdc4b08611043e128423c88b5093a1dac1c98067134a0f3c0a8821504390ba617482da891312243a84313862603125cccb1f1731375e2b28b9e97332e641714dd581622d0a160c30305812766070833e83b3356c6da41d783ae27640ec4dd3823636a26e8c74b1805223e44788e09b9f228c45087e09b9b1d2c4334dcb859a23726e4cb6b185a1d2c5998b5e9b8f049c2328392938327044ca4dc59356195a6e0cb3911c924761d5891c9b7f219c6914db999e62c7468c4db1822604ac0cd486390c62c726d7c6e518a936a6126815d0339369613c8ba3800a2e8a6d0c82912ee26342b0877e9b3f2f4c5ea8b5f069e09ea6cecd3113a935e66208d7896d7300c5b54d31849a2d3a5b5cc0d16d6305c6984d9b9b2e36566978c189b2325846318d8f927a24ba6c6cc410975362e3a58c03182d362603a89809b0f17740ef4d8580760c241704d83974225dc2b08585131936064ca887f12c2318c48b4d7f881623926bec111133d19a6442887f0cd135ee23682050ed528364368a0c9af312ec4dccadb16390b8e17289b905c535de4788b390c96256445a4d7588ca049c20489d5072931565698c54953f22144368a9b881234f2527ca67172a2a7c527496792ce2a6a6adc3cf07a20cfa57bc94115ed216642987971061032e12f82f305ea13e407980cb10b1320e3068c8296d311945b44b79929a251c4d045b7932613cc2db85b91ab5149629c8524932f21fc4af8b788dc7116c22a42858dc60a124bfc97f132d22ce3a989c6861b35d44c742d1861a0b444594d758bce14d46b9c96b1886323a6b8c6930d2a0cf26b7c1891326146429986da9397272c4c64d6d8c1a15326aec7671ab935ae39780089ad300142e54d6781220cfa6b2c11f1305358e63b8ba09ac3182c2f64d5f81221d3c4078b72853f122c1a284f3053d357646788ae9ab714642a447458ece1d12611c6a51845356630388d107f9355e39387029aab1c8c39a8aa29a9b31dc3fb8ca0944f2f045134d1383e21682685c86712f92b6e66a8cc113462b6a2fcc6370c1617e2684c83d0b391da64178768984714ec6504a278e3a289a5c9c5190a52200a3b4c75710ee1da2584c7570ed12c164ad8b0495871ebc5c94971958a25c416b8ac30da1289e3a58afb017d218e66a8ccb19ba2c22346c863001112163d5848483c3260c0f081da887310e42f246898eae1f8213dc6890d1a0d1213ccc23042a309209ec279027a050c13d45bb8b961ffc2798a270b7520ce63b8857106519c64b584a4841305642d181e3041219c20acc1e5042219c2099c13302b10f5e09383d697b71e5c5ed4d078e361c544d04265849609941214c8d83ca166a545c565151531fe68d8d2e98570bcc17a84f9069e017c1378c4298171d5c5114bf5919e0d125f9c4fb1919273e6d18da7139d0cae12683e506560fa450c898d141e264a5f8c9fd0cad11664ca845908fa11525f4c45908ba267a580c479129e0e52507c7ab10ae31fa195c56b06550f5e23c893d07290cae19583d70f5e264a359cb01141e2fa43594b0797d2341a487cb01121d2b2e5808a0f159502fe5f480bf1855105e5078be9017e105a267ca0f017e2fa42674a5796022c1a527cb01149d265e50789968c4302fc5f48620946f283c51b46c5941e1b12016c0bf0059001e50780bf17d2295c0034975817e2fa44ba44d5817e2fa426a446f941e2fa405f8a5708dd1c7605f871c969702fc5f48b4a875f02fc5f483ae869302fc1a4438b817e0e2a3a5cbe90e9513365f480bf0999284e5f48a1280172fa40058bf51815185658086148caf2c0432b4b1d941e342254acbe917e528465f48bf09093283c68543d78656049c1f183d717421e743cf88d90bf616942fd83951726264a2d2c47908ca16fa0cac03f0cb20652277c4ef10920b92277c84509de1672242c79716390f9e0938465073d0f66295870d07b207c42ce43d98e1a26fc6a685a486570cac3d5899286572a541f183d707ce0fa41f2890d1326354c41e856b0f3e23643c6882d15fa26543a1812708ca34f41ec8485089e0e7c3f78a11083e184c3068983067a148c401850706562822424c8491a25350630382b707f9230630388c107f92a566a08d528dc31b8454a4d53907a15ac414400f806a003a6a7c09101e1353601f884905b9350e08e89829a8305dc0bf8c769a7f25ac64743d9932a1d0c093846507b225b41cf88c3116d34f60938465072904b60968982963b20f42b58b1c9a7715ac381413b872a04ec1cc4b059602280c5824d398e92303269bc121033a02740ed4d31985e)))) (q (q (ReplayFast.packedGroup 6 0x11ac687850713aa26a203ac90d13263494716890f1c7624344c983fd1a4a38b4487899500ea25b44b5898f04d6335c32081671bba102471787a10f3a024c6c28c9b0f960f3c6e34075932a264c48683fd1c5a22b43b68cf31a4a264c4ce8cc118722ebc1f580b313be2a5459383a31932284460389f3088228942528cd5134628c45e086ed132a283c59e897f1806264462284c71692338467b8849146e28ec48688ad0eda0b5c6a88c3f07fa38b46f78da31b86040c2b283ab1796239420487a1104a3614082843b067a0eac62986930bda04a4158875b0312093454d85a5169e11141c98d7516e6024c03a8c6c8877303c67d8c4109762b6c58e8d1f1a66352463484df112e364c5ca8a571b56365c53689e113f6351430a8d2f09a6346c26084b10cae13744fe89431b7636cc4a88d59159225545174105867a0eac6928cc107d602cc4ef8a95180e27cc2208a2519aa268c5188c03132231142638b4919c233dc4248a371476370c4c78c0d16d61b9c62986931882364c2f684bb0c8e0ac456d875b12aa2c745648d1f12ea34cc4be8d4909ba31a42588b950da9040e2958d25132626746608c39175e0fac05989df152a2c9c1d18c991422301c4f98441144a129466a89a314622f043768995141e2cf44bf8c03132231142638b4919c233dc4248a3714762434456876d08d635442488147107a0ff4716890f1bde368c6e188290a0214143d0884d10aa1fdc71a8c7b1b2610ec32386bf0206264c48682d7115a1db43fb883d109a0ff429588551c6a102435f87ef0f42041454587230d9231dc1d585ed17b204a4158832705a2118c1c983d1119a30ac29782e10e3613ba082ca8b18ee0eac3498ab31c61040e6078cfb188212ec56d8b1d1a3e34cc6a48c69172a36ac53689fb0c2a134c260865713fa250c6dd8db307a20f3c19f80f5020a040c39b4cf3849a326c2048465024e2d3c03383931aea26941e7834b067e33cc5e54e3b9c72263c4b589951c72263c71f8e39131e22b43b68a8b075638ec4f34e3f849a08fc120864104de2acc62a853508661bcc6f044b5929e12d271ec82d1b362eea71dc8ad04de31ec5598ad30a6a1fdc4024e3984d6279a71bca8b18a5367e42987971775226e5938da3133a370c56d8b1d1a3e34cc6a48c6909be367c295883d1136225c4048bd911ce366c71a4d9f9b262e5452b8dab1b2e29b44f089fb1a8a185469784d31a361304258865709ba27f44a18dbb1b6635641e788cf12aa367c5174d9b8aca31da64dcc3f112e23946ef86410696003c7174a2f92ea1d244be46d59a36366a35fc98f151631dc1d586930daa1afc2f6490f998230e45d783eb0166277c54a8b27074632645088c0713e611045128bc10dda37bc4ca8da3133a370c2b080bd01763544507883d167a20b44bf8853180633544c889a3188a28c42638b4919c233dc4248a37147638cc309860d0c22263c6078cfb188212ec56d8b1d1a3e34cc6a48c6909be243c11a8a2f105225b445487f118ee36d42918a6713f6185426984c10cae27f44a18dbb1b562e546c98e0910060c7c5f14a2f933a347c6998d491aa231a426f8561107a20b442980bb017a37bc61c8da31b8608d44148c770a4638dc5fc8e2f0e92219c6da897d14ce13744fd84b10c2a346c517490f907a20b44298d511bde30e44ce8dc3121e27846a28d2f1a3612c426e8d0b133a35446e18def121e27846a28d2f1a32343c4ca8c7508c6113c2838163193538de41e856110521e8441680bb017a37bc4ca8da31b8638bc6da88b714ce1fbc4fd861509a6130432b89fd128636ec6d58b951b2631d47048803063e0aaa71ac36f11e21c6c6254d0b97f21d246854e3387fa02ec05e8e2e913714ac4a7889b0fd538c637086dc9c5f26546ba88c313aa1282716c993141e2632715c98d0abe38ac29c88329c57263442b86db0b86202c2e54e2990721e344184e27927217123b9c78d10ae1dca712c85715e220b2711c78d1bd22c8c6ee856507561d344594833907a157c41940c98676032427c898a9c43250c7064e1f9c361752214c87f1902386c5e58d91081234f21b0c07913a90d7e48682e905c20454076842706be0d842144e1d8f3a2eaa251c3ab081200f46ee87a10f3e31dc16e874d17b20d5c168c3fd064e102441e852b0f321f9c4a682d1094623fa70dc96b0eda22046474e19931e25ac29e87330c220ca270bcc99142138566cb84d914ad2fa654c8be89c272f344e24d1584a6058c68a4e118afa31da6abc63b1aad1cee7058c2c82fb2d7c0be873a97d32fa44274e0f96a604345a84a2f9a5e134c6a284c113c2195c26c8a2e9c1b119c3ae86151356134c32b84c09baf13e44c54d7d8f3e1e7462949db82e2375a427c39d13b60e5a007c0bd001d20d641a884f10611f8623c84630fc125c65a8810f1af919be650833c8423263c31d87270c2225c20f2c21103ca19ba705c6e7181d13ee27d874c9bf737ec26e49519b6636d438283d1079e2542704c0bb017a30cc64dc11d1935381e5e6823e9c0b00ec6784e038ffe0d12700c15b0fbd00d601a82e0994f329c4c74dff8f2e1dea6fec4d91b5537ee6e6897c9bbb20f446e8829164615943a64b078732282c1c9497f964e2ebc6ee874b000a2c1a258ccc119aa268c4bf42d185a212c2689cd130b3937e64688b729687) (q (ReplayFast.packedGroup 6 0x1dfc6c880bb1ae904566c08d82820b214c5fd40c9932a2a7c4c78993141e2634003890d019209343bf40ed849a090a064ca0f131a184471940a595a635ca03ac60d1269001e03a887f1326257c4868c3f0416093400380a5000e01d443f89930192330c082898c8193001c126807510fe264c4af890d030602c40648007030600f4105807510fe30fc4c9895f121a051c223843709222a6c49e81eb1c3e263c6ea8409189a190446e87a113160b7408a80ed09f203140908bee81932c9444e8551131e23741378c6315a60c32052c945122e171470f8479024e1dac4c781d500ce080403c80c9014a0872064c4091a2a379c06483948307264c507898c800f30e45d783eb0166277c54a820b17f230144f9844100ea21fc61f8d511326257c6928bc1133a24346e18b271c4620f450783a31982163459e8c990dda289466a897f1422268c5188c030ec237c44c88c471882131c25d8b4915b6332458e8b0b109228dc68f8a3b1a66352463484df043634944c9899d121a01d4711883d0b1a268c61c8baf07d602cc4ef8a9504162fe460289f3088233045128cd514622c9c1d18c9914222f043768a0f167a25fc60189910ec237c462384c71692310425d8cc91616212451b8a3b15b62c7468f8d331a92354463484df131a093443f8dc30306082c6928993133a243403a8e23107a16344d18c39175e0fac05989df152a2fe460289f3088233045128cd514622c9c1d18c9914222f043768a0f167a25fc60189910ec237c462384c71692310425d8cc91616212451b8a3b15b62c7468f8d331a92354463484df049a21fc61f895f1b46370c0a38447092210a454d898f181e24f43e488c103d61d244338a6704fa25f44aa84dd0962346c6978d4513c213646d58dbb1286119c30a84d30982195c4d5875d1b6e369c6cc89c9024e10246f084a11af6266c0038deb03fe230c6878bd506620ff445b86610cbe29443b687711239060e50c864102ce102446e87a11b0a060c126887f12be18446c88c6308520ff46ba85810896049c6f080bb11fa0e4c0508b908307263c60787491596343c3bc8469193e0c0c17182e10662060c0ea421b9bda251448b8d931c3e2e544c78c0f14ae1d244338d9712fa278426e8d45096231fa105c07510fe30fc4c9895f121a250459085c5125e1a8434f8cb518ee1db45d588ad116e181c309898f12be358c715857b1c7209ac21f8447086e24c44b98d5f109d07ee1d582450a7631ea03ac0751326243471141e588ca2b02089c535043d04163c688b30162094c6f489af187e2f2c320826d04ba2d0c122826f0bcd040e3c888b3067903fe4ea8d3c819b203c3f340cb8e961d8203ac995153e26540658611131e18343098075007a094c4c9890d0d6602c4592826b028e12441228641081223743d0879d05c20b7408a82f305ea20fc712805f08e613e407f847d041607ea065c90d13260ff403a803d04a61acc058828900ea1acc05880cd007a2434082810304d62d0c320840911ba1e8417082dd05e60bd402f80ca8207330461c8baf07d602cc54a80cd17f2301403a86b3020a2cf41c58c99142230044c88c45098e2d245e086ed1aa2277c4f98441144a24344c983fd007a37bc692899d1b86263c6068671182e33544d18a3119c233dc4248a371476040c03a803d01622f844c9898f12d6323c70d8995187e094c32083ab048a0d2c29d826f04ce35d421985e7117a22ec136825b056a12440a3803d132624343f781e505d2102c08988e70f42208c5cc880308b6086c0428c3c856b259c28f86eb024e28f2081c8e50812237417487a106ae0b846878303020637246bc4289964a22744f3898f11ca2ae4137896b08160c9c15a86e51ae61d6c1748535107e0d5c2198289066e0af419c852e83cb20fc1ab8802820b30fc01e8993121a215c0828b430c821024174883f105a16d42d9866c820b129442b898f14fe25ac70d87330a7a1b4c36d8d410a3235cc2db81e504da171a066c90d132601d401e80cd12d6263c35980b11686190446e84090f420b8416e82f305ea10ea066c90d132601d401e8105016203345a1864111ba10243d082e905c20bcc17a843a819b01d408280b1131e264c48688ad0eda30fc01e8a8b1c6e128c5e584090fea1e844c582e906520bcc17a80cd07ed1ace4c98a0f1319040e68f8d331a92040a252c1c51add10ee50780cd01e504164c98a0f1319040e6348d1909be34bc44b8d451b26278470a4075998237bc6928bc11872368c4c9899d175e0fac0598a9513be24346e18b27074632643768a11180e27cc2208a251c5a243c03a860d0c22263c607845304d631146a88a0f1b3e131c41e8b3d19aa2d244bf89a319c233ec5188cf71882212425d8a3715b628ec58e8d1f1a66352463484df1c7a040c3f888a91b6a299c4fd861509a6130432b89fd128636ec6d58b9509b2364c4f08d451a5e346c25884dd020a228c472864119ad041625a8d0a820726746a889a319aa283c59e8611181e263c3068b27074633046f789951872368c6e1810310aa267456d8b1d1a3e34cc6a48c6909be1844607898f1872368c6e1852b113636d445b8a670fde27ec30a84d30982195c4fe89431b7636ac5ca8d93129e1fac45188e50c82335a081ccd70c82058c0b388e51bba1e8463b834b1c5e2f346da88b70d66) (ReplayFast.packedGroup 6 0x2d122cfcbcd048907ae4b181ea84f72f4c13d8bd48b1f318c5c3458d9866283c4c6455b82ae05fc3de451f82ae05dc5dc450382a6276a0fbc17f0d5207da1b8c3710b1d135e50e84d68883110426b44ef943a289226ec4411449134e30a84d28997185426544c7909228da25dc8491a3d12e64248d1c896712cc54a40b381662a52257cc47098d12ae5ef8a10850b0a144c7431381620c4a031c0631329087610e899489472f8c4ca446198ee2bd222dce271329112e3db8bda881f1eb45844195881e065221dc85306ce215c5b882fa8867054c2ad442d82ae2fda214c1531789109e0088ae484bb1c6c12e43f786f638021e5c6930bf10f262058c4e875b1a8c439860f0bb10e6602784aa833304a4257418383062daa081c993000e0eb41d084a1132a257c43f85c5128a0662007c167001d018e234850708a1001e4c9890d000e018c0818398808700dc07e81b7008601921dbca2f09b9040e3c68be70afe15f45f28102873337a4031435f8e4e2a8219cc9d504390cde4c786a50a761c9c2f34329931a03f45c0431384a6384a186c4f309710b4630782d085eb01e40ea42f380f2217a052c96b01490ba6022810d08e50b464c7853d17050af630183fd0562339a15ac465089d0a26281890280e301f403842878a762a320afc08f1b11056e0af815b067509f65a584dc84db0f2c1e4833e83b307646d9425d908e312a12dc98d0ba2353a115c79711b9018e03181a9024e36a2112c9651ad5018e0038993121a18ec031899512be21fc48b8b6511b9018e003856b153e018c204803d05d220fc414890d1326001c031803d05d2089441f882d10ae1e8417082f5131a0d9c058843a844b263c4b5825a80c7001c31d8993121a018c4ca895f10fe245c46e86ad0d5e31da108c4ef05c107e6616897883071cec67d4159862617720a4cd251a5d051e2fd8ac280c7001c2b58a9f00c5050e4c681c10b7501ae31084ba80c7001c31d8993121a354c472879d0f3e1404031896d12be1fc43fc806b02c6059c112823902861f8c093844d08ca164c0ea805913a9050e650833d0c1a0ff42f68129112a113428382d11aea11940a4406b800e264c5078211121a354c3ce879f00c6257c4b6898d04d6102441e85050f42003c03586fd0df209340a1823b017627542c94143848e051c248826d007e0edc19e891d0c1a013c1fe80ef012638ba035c993141e2634003800f0a02018c3fc896d121a354c3ce879f04ba18ec472821119420cf41a6860d07fa17b40948895049a01ac05d8d7480d709ac48682471b62051c213842d1aea050c035414980b20752035c0931231018e0038993141e08444868d530f3a1e7c280898d04d618ec41e850511ca018c0b38225046e01ac37e87e30292225c09384651146228445b81d50fde14b43f541499aea0d2c049822b123901ae3d0863b0812361441e898d0a0a1e7c3ce890d04fa0a2401f82e106060bd402f80ef067e02540498ca1067a18342f68129112a064c04f89d50731018e0ac80071326283c108890d1aa61e743cf85010c762634472800f00c617ec12689c5017635d471783fd116e049c4ea88a31142184c3f78983043a1fa2031c24d121a264c0038d530f3a1e7c280825d0f4218ec2048d850422283c4c6826b107a14144728289007e0b8404b830305ea13e404880f10ba201ac03189bf186a07e40c1846102920d7a115c04f01dd05661088993141e263413580070c76102441e85050a02354c3cf879d0f4224344728147047208ac11d849104da00fc14486fd0df20a1c1db859f067a05643068c54851320f45bf879f0f3a18ec13e8327051216741db852d067a18342f6812908ca0752144c855109a1c4c384864b0a5e23346e3427d87fa22dc3068d4c84db0d7c4fb809705ea017c27c425d8c7625ac3938611191e2ffc33a8ad318861fdc38186dd06221c4c38486f10a5d08464868993000e18ec4c78727156625ac6a9856b059a1e7c611874d0421096e31d898f0e4e2acc6e58210848720e410fc857105908762318507089d066623c884e819311944ea844e800f0324003878d108a09346d04115931a14f44b585310b7a2bb43a883fd116e18243b385ca8193045401e8253000e0324134815d13262a5c122898d0af6215c416883f08120ba20c1c77908d2327a08ac007019209a40ae8993141e20f44c681991326283c4c6883d000e0324134815d121a060c4af887f022a16344de800f049a335c0768da10af602ec21f84470f421414097866309f20bfc23588ad116e184c49882af0e9e29cc28c80030415060e54f80c91326283c4c6883d000e09a40ae8183049a335c07680bd017631740a384911b3e36841b387a1137a37846bd840913aa080410181ff163e361410e83e6833326544af887f0b1a25142e28479128226f4204876b0332080410185dd049a335c09384f91b0615ec1c987a10a0a038417f421d93b20bfa0c1c007019209a40ae818319ad086e2b285690679060e4c98a0f131a02ec003815d001e060c6ba420b89f20cfc15282fe8307264c41e857b10521e84507898d18ba215442680bb000e0574007852b0192243471a83fd0c2631d43ef8e09030622dc4b687f11006141c5f141838fde0aac28388028193001c4c9898f01920456126815d141e20f44c6800f022a20f4126887f1b42))) (q (q (ReplayFast.packedGroup 6 0x31cc4ca4b09803a00645af4b058046007c5af484b8736212c0cd4af5932a25844b74ae98ea20d1451ac76714692b960938409130917ae4ca85d50bd528de12d8d5a844328dc4ca41e1844208b40f049bd91ea24d2180c2ff137a0c022e0c5c113292b8e6db8ded1609130e24d837309852b7e03e81d48573071c0e0890d05712af61268291193d212e0208ae280d301a442546018c022af2531c0c503b529862bb885b01a908ae4858be70455259e53188e090bf217c4ca42f98846013417c8cb883fb07f44c7485f92ce2984598407b80f6217a56dc46b0f4e0bda52bcded09b2175c5f58a56851f0aa414741d789f2083404181d695971f140824ac792161e5c51c4779849a1de24f8c16f023e27c23acc3670eb22eea560c8f311ed2ae65ee89b31c2d2ac61278469191529de2348b5a8e3f220c486871e90272004409874e926b21b453b48658612381229bc6ab0a6d1d7641f884105c91bde486887f15d1145e35685168ab30cfc14e85588a97060c6c642fb9326214c3a042a59b8a2a2c4e989350eb903c65c686f6809326ec17d804500920cfc152833a805f21944c94025805e0094078431590ae152a108c98b04210566100820302b20c5418d833e955f32ec553c33f09f20a9c4dd47898f861e22552c93f0f862d8254ac7210e5e1ee2546c60d0d7d208609388209517368c6cc8da7139e36f47104a299452265217cc9ff05f115062a08a6394c6237a544c64114ef2434472477d84a61df2539c885121a28e2349c6931ac1012e0b9804a94db30042298c1d158d29963c68b5c8b3f094c2cf4a558c2618444b94a518a5620f42d044cd907a1eac3cc87ef1059087e2af821e86830a841a04133903a0cfc2ee813283070e8c5028bc917ba300c266818300d5147634d851c89ab23d446f444f932a11941b6844e831713540c54a1180f22842523c36b103a29523c8c99310ae1e420fac0a1011207d251bc6a7124925e64ca87c311311dce42087c30ee525264ca895f198d1d2e1278b248bdb20ec4a4406b874628145e48bdd0dda1d2c2f68bf909aa01ac69c8978945f0ffc57f42ad93260ab455349d9858a2762514c4830b0527664c989d90ad626545d087b7132a1e7465f8898877f04941df8396815722740554a258e5a29ea50ec125013e0e4a508c12716dd25c64ca854312e127f63d5899293c31eec5bd49df823e1e1a4edc8390eee25da4ecc17506e6107424d83f907e1274607089ba8bef2634289833f011e307a0d8c5f70729027e04f8089036126fe2a18cac81bb0bec06e82f69357257c4c9497f86c603ca215c125085525f62bb8cfe90e31b1451d45238a46286a2e6c36701a90836181830904190a2e576828a842725942e6420d84260832409c46b10251a7e438869e8e8b264c28c8745068925d6153833e81571774055833e92e3257c48b49698e22324a4b3c9950d4e31ba4acc04705f525161b3861c8baf26543d785d6926b185c6db493190b6127c06a48bd8afa2eb218cc8570aee26d2109c21704260cfa176c98d05da0c6427c4131826206c215bc53d0a321d9c4b5880681c7036c07182fc815701fc05542af855e0adc36948bb8a721fea244c8bb117a122248ec46b0ede0bf248cc125067d243e6008adf1b19240e39f89b317b923f62a189c69137126c058889a815f263407d80ae913b080444e48a990ae201244ec1250f0d226e0ba8271168d17062e08a650b7d09b661684ae842b1bbc5528214821b2d4c5a8810d04d9223e44288dc84db2ff413686ea85a3263c4b582d0843326543538961043121ce67b84c6800f0cac0034849871616ac59e47df849a1f7a423c88f11b9211624d87b71329208e43f85e889f71e5c27d8bc68ed3263c30886e50da21da436c480382061eac4c947eb8176279a2f4c98f12c218442f48b2f0dca1da614187688fbf049c0cd47cb851a1ef659985b0806b0b1c01a44d3958e134c5648bdc89a730c45d184d28f2314f440047358e4e18ec37c400990aa25a439a80088ed322d416b8a8906891a161268a1889932ac42644279931a2cf413c44d398622b1c59986848983134c260473b9002291c3a746f98e1a34ea375c97116a5062e4bc8e0b00d5050e0c5814289cf351427346e396fa338236dcd4709cd040e19581028dab0d4c06246398c221b941d8895918a910be393863909ee10ba35fca77155d1976514865c8d67181436c40cd8a5203321d8c6110dca19d41d8834484f330344c78bf917822ebc59383a30dda25fc4338278880b05a420289d101d9025e04b833e8d3f1d5c4e345b5849a16d226dc61105ad132e26584da8d0f181c457468596be2f722dacc33138904564c6885702290ec63428687134109e669183b1166616d45a98b5112aa04340028278881f21dc207467187161bb2331ccf70971198604989808cbf057459446578716192e5078b3c8c4311ec37145f390f21a8c2f9860119cd18560ae80ec8c130f9408146039b32369c6de894308ce134c2608dc50eba185c6db4087810e07522fcc04500c917b65fc8c010ec237c22eccd351a9117466db8e0c84fb2fe426a8d231a7209f218cc0911395083e42b857710590566062831902b10836107820d163d172e321876907bd16ee0e281890bc9158e2b18c228b6f0db454d45b5975e348c13e828d0b6316c45e945b382c6) (ReplayFast.packedGroup 6 0x1cc641b882c89131e84162877a861b26343a884890619066e01e840b0e61026604c809d033529065208994944b102c1ff88e494172dbc6a940d981b2263a4f0c2a91971256638889498c6234ea464c5350db9230641e8563117731dc31e47319a221cc2415c7c5117519ae5ff8d56826b04d453846678cd6199c1fe48038bf625223f1c4f90846256458c476580ba30544534743836e36a2398c40b007a0b7237cc90711d6239236cc9950d5a2522346c9950d5e25e22e7c98d0b9e21442de463d90562964414462597660412105c79718ee082c63e459592ca1cc4484868c87b31d944ca40898112264c1ec899506f20dec619898d141d154e10085528b270c0c1848c9e87b3264c1ec80bb131a283a2bcc90d11810f664c980890f860f644c987c3011215e442b8ca916c6164c1a6837b1449164e04489930f86164c2c643d9931a02f44ea83d91131164e1bc88988943049c02043d98d5e1ab404480bd06ea31dc1ec4459824a18921ecc885060d0f562048a0b199a36721e9c1271a090c1e31d82b5921a2372044c579047602243d0883d174220a43dd82b4851f220451c423788f211942e0422991f62d3a10ec43111b908562ca8aa3120e18f20f3c3f915f906763c6856c8283102c1fc88e4827f0d5c01e89d682330fe420e83f081d31f0c10f408983ce049c5b9822908ca019c0ea81db0a5a08dc5b98229170e263411d81190112263c5b5883d017602f42bc863b028206740748e0903460cec4c7872708ca20f41a68d650c2604fc6868409007600fc66d859d189233a410a86d912da258422a41e781121cd44c741958e9a32b2074c409052e12844018041067e038407489e1135105063938a7b0d4604fe393883d0e2229ec2ce86a509ca31dc5cf41198112263c11b8b73045204fc08c898301021cd4681413f970e2634044898f16e602f405d833b052e08a439a8465134a1282044c993051e15e45b9823304522e1c4c6823b0f5637a42048c5d06ce123405e8b6b032a005c14b821d03ce26343d58de908120a5c6c2801708b220f4386852b14a20f64108846506060c1c22a8b47090624341f386f9131a022409f8593067d04fe30980891aba0cfc09f834f02820d141ea8d5907a61a1a37cc7350df20d440918b010a351be619f809103f9079e4df8465024e0ad4101820103aa02e427c852d137608443888102832b15e411b82290f5610246a9879f107a2ec462e823b0b1a38241a68117023a184c19e863b121a079c5bf87e308ee065437c87f90fee119412e8721115e1d0c52e839b119214ba2c9c04d04b5079e4df81e70b250a3e2bc823716e62e1c4c687ab081220f45b88127158608dc08b858d00de0a3a561c92710fe2b0c4df8a9b15ca119410182a3052e0e6c0668e091bf2184c48683fc972325b44b184548f671ebc3d982b4971b35a419f4b87941e264a5b8cb7117412e0e34c88831ad92e0601d8bbe96f7265443f8b0a9097019c4254b73932a1edc2bc8ba116e222644c94b718d5e1ab463b4b6b96d61eac4c94b6f8d3631da5b5c0b1131a20f4107899294c31e5c530412d823204b21cfc4630b4e0a84461839e87871e7c1e144c9931a1cb42bb84c896cb0ffc162829096c31e3468048d1951e3582410c297104117d608f846500cd106609485f51a09101624d8404854f008401182c509f20a9c20c89ba85071b6414186d08bcb071c0c481c508f2119423a85e50f5e265233fc36d15320e6a28ac4f30cfe1452343c8d10d0d2d7644088b2969f1e345974b4b84de09c45594b4792da1152403c535101e201a5a2c0b3096628146fb8bc0968718ac70b404b816e00cc0254b2f8c62259a18ac9930a7a25ac18a4275966209d4597879f12cd2cc6440879d11cd2cbe13a874d11c926064ca8481132a125c22a47d190fe243447243898c562434472425784ae0e223b2c8750fa11cee39d89928bcf1eac71442fb932614643b287ab05f50ace4c785e70a6a25ac30882b30dca0d143a88767117124fe4c7896b0ed11f4649f87d080ef01dc04789809653093412341b38366048c0cf4a29932a118c1b68a289643264c4c785d512c62ed258ccb19067d2c76486848a95b7102c1fc8966957b0a8c0664a8d8dd2188a545c90b11b929064af8b0b14822492544c24f0489073629e81cc94bf15ec38082448e971d2c4f58dd48f2b258c52f440f8f2a103a52fc7af10ea363a52dc63b1269233631589348e87297445788cd073503ae4b6874281cb03940758392884b097c2124a25932a16b444c43bf996227e41df42b5856a26524b6c96d132527b63a4828d131d26fe232876a8b0311942c089948ef31de455e44b389662f4c05983eb175e27b45ea432393261ecc19148ff881623fa0c5ca5f1aed01ae0c5806a932f055454642ed85e20bb2419c7ab106518061248df2875f05c43004183875e060a025c011009523f60aa89be8a970ebc2a540c9819226520bbc17711f907ae3e181ea925b05a454449158aba2892143c7b1050d188631089948e6b1a4439a4225922a0892301c603151516ee0e385ba91671eb445949278f5e265a3e8c995124e296c2df47cf925a265203dc32100f51bce3d08ada851f0b0c14745178c6a145a29bc7d10a6d19764c7865d0db1085637982148ac71ec42b145258f62149228fc7cf0a3d240e4818e169617)) (q (ReplayFast.packedGroup 6 0x13742778a6d18720e0439483811872038c2dc8c0d183630c4612865f071628142698727099215ac3638a7a81c71e5c61c8631070220843cb86310e6a038c1c58849167616640da40e3940a2f7c5d58ba314e605742058d3d10b2038a410cc0d183630c4599865f071628145ef8bab174629cc0ae840b01c634f2394cc6b1329197e61c8b3d14c116e632f85b88d4b0e2c5024697967a298232fc175049e126c0448a748b732f7c67e8b1b140910ce5fc8031034e313c21985b90f2e2a5c5ef8a05109220f22dcc24f131a2cec1c58a0517be13f4134815d048a15ec620899288671b9c4be8b3d07162814059800b13e6285c6028c0f0e6a2fe21c0c98f181e1d245c34031870200c41f580b30b7200c41f580b3001610cc5fc8c0513e613bc536890307162cf461145b9931e303c0dc874909de30c460d8c05180e2fe4481838b17b616e459e4657931e30343738b868b732d0434d869918ee264c42b863d17ae165e2cb8af2836b0e2c59e872917b6252435186a518ee06d2269c89b17822f242698cfd181a306a24cc53d12d63222219c73507010f6614e898a870300c41f580b3187213740d389030cae264a09ac857132500c65d7825300621e8416282c3026a1e842b58993107a18f209acc3909ba2d140d38c4f026a30e426e8c4f034e094c5d780b10d5a30ac5e68bdf05e628145f6838b17b6209c59e8857132504d659d838b140a2f7c0ae8269048a206c539813480632ebc62a8a050166002c1ec838107b200c44ec438197be301c4f984ef08a629b45fc8691175e1c2c39389488373303c4c7800b0e92285a0dac0d5173e16e421941a78016301c4f9403187b22ebc0d381b907b2069c5d78c55140a02cc005838100620f640da81a687032fe43a48c0513e613bc6188c1b18d6303a0dccc6b131d06d60ae825301122c3c4bc8992836710240d941a787b2315450280b3132a00c44c78c0d189e13bc0ae8a0501662ebc39a8bf9180a306c6188b33190a13e40d38711175d069e0d3840b11f6038c4c541a7975e1c9c4a486a30d4a31dc59740e3977a2ad2018c3d918aa2814059800b00621264134808902ba094c1238491092e2ebc1c0822918ce10240938ab508ca01e45e181a9034e06e40da81df040a17740718b988933301c4f984ef14da114c39a8bf888db15ac46043d998aa2814059800b04a62ebc0188c3909ba313c4f98c05180e2fe45ef874902ba09a450b865f048a303c05a895d02ba094c1348245016a15ec32f89cd0932124c4ca869706ea04d440d846d07b2264a236c821156a0a5c23681b9036a2c5c5cc495d98da28145d78bdf12ba111c09a881b070200524aec95d175d31b64ca838118cf27d46ba495d989a257262ac9930cad1ab661c86ad09b92ae627984fe8d5b02c4627826b131112f63568d6280630b1c25e8c55097a2814059800b058e003461c804b0062003c5e0804f131a2f242bb8ab9180e27cc27784531882264a62ac4dd140a02cc005800d13e6301c70b804b17bd12f6163838b097a2cea627cc0d131e002c50b89f30dce2fe460247cf88f211943e74c4d90fe30fa014c4a50e8900960128029032531263d78992988f00ac19f4c45908215ac31e41e383c6323213fc27f0fcd2b9e44a8ae681e311cc1b380f096d30dec5b44c4391de24124cccbfd1c1e26644aa40a181421e1a542cd5b07350a966c98d9715ba250c23382a5098121660108019049e177403f89a6815f2634058826b015d1d1e4ca8507150916b64c680b1065105de4c987ad0e8d03ce0bf85ad02ed014e29e88570ff500ae015805301e510863d5885887e70d9421083f29047243441146358c6a3312270c98f0e66182c2704c41931a215c25b4015802a0a5c6ba4731909a1cc261ac2c502ea046208bc117067525a6356872d12d128864b185d51249168e51085a280e302ec03846ef8dde081c4c74c2d99aa268c5184861853a0cfa1ebc4fd0e66218218ec31d0fca0a8c1eb4c2b82ba161243dc0fb10f52bce31f879f15e5308e507899297bf2f044d98bde983b29b46f24c158ad634225fdc24d1c0d1dc6420877092bb258434b887f15de25720edc6a319cd0266090809903b52e2e23c84690431289e5138866968725b43b449bd96ca18ec5f5848905210cbe384871313410cb6197832d03a923a631d88e888bf1db4254440d93261dbc5c543819c2e2d0c4de425584aa1244206845e826f0e0409b4a2d88ca0db422a4a2b945628b45008ce0884f109c155899310da34fa376c3a30dd92fbe5f787e690c314f443085c697ef0a8c3f34bef85462c025f5c90d0c7635fa06bc0d702052f8e0dd867897c3329c6c64a338f5628ca5efcbc917b9148e41e85650a452f6e1c5855f16792f1636486cb0cd92efe63b874d060d0b2616489a89773257c3d7892e976b263c393863b10452eb667285dc9757244c3cb88e083cf0b140f344b58fde12d20e6c157131a1ccc2308857039928262b98b9714112e8e4898dfe970f306c6184b7f9c1e36925b9c63d105a1f1463b4b718ac2067452c8a6496df1e3431e4ac18f1a2b025b5c7c10755066e479819a96c7289c6df44b7931a1ccc25b4b4f97a62f54345868f13412bf6436890d11692b0e4898c66955727746e94a71907e1edc4164a0d8f6e308241bc90d15551dee1838b410a8a2dba3a8c78d1419) (ReplayFast.packedGroup 6 0xd064c987d300da0d9c3a041b388c60d02021c98d10b6102402189dd0f420f640d9833e93bb264c3d58d5290b7264c3d584331bd22f9c65589ae9063102442d47d38f3e1e7445e8c368e8303542be899315de1eac06a88310afe2f9c5c7845f0eda1f4c3a046db9a3226dc36d413193ba04c419f44d1948a17642688bf497b727ec5f8446f88de13025e4ca450bb22f7a36dc9f31336134436d8bc888cf2f6c56e894311a2119c2604ad791a21302152cc19172a2724152402d95ae00b2265cd9709951c3e51d8aad0c8e1c3a152cc03054929a66cb84d917b62b744fd8a688997364c5ed8add12862344265846788ce30165358b950c2e368a601cd9717b52fd65338c6913f612b45f8c4c11b7611ba5efc64718d22f2653384ad13f636ec534c4cb08df250c5e1441788de351c20b44ab979212aa26cc4d914d12f7626c8dac972b2e545344bdb972a36b2525cd351a9527ce6998a4a8d3f1a7c4f9400b801627ca4fdcded13f5280e6f68a02978737b45f84bbd9bde27ea5d6cdef140523466f78bf088bf117c19e43df8e9a0f7a0d9c15d036518b6396862c8cc302ec33041cd82a605540e645ab82e205fc46841e786d6079a22bc1710b5502fe34a80be85f7058c22b404b83820bea006c00d009503ce0b880f28d2b0e8c34a436996f20da25d5c0030ab12e662328d86805b00b45ee4b87921a18ec4724b7d852a066a46dc6c51489190e2bb88570c86236c32288279766209a4b4c69703f10f5e00583d68f4b21dc3d244bb8e7625a425d4b5d96a617845a840438612010a5a4c88111b92d1e2328b2f0ab1011e27c8047067d20d63cb8834968b11941df4b2f88ca32c20d9c253007a06ca527c34b18ed1c3e6348def149d17b638788f10bd904fe01e8357054204fc4ff8cf0881b25ac29d840c81b7036c081428385060d12065c0cb13f920865e488208b97303c2e5898e8d3b1a745524b1b9ba21e2a587c49d09752b463c68c4495871e5c2474a7b8dc62812500ccc914f5172e6e88a008a1b190c2b1850d0b9529ee38384b894e700f401f8c1489eb0dec27a4a61811230e2526c9d5073928b66c281b710c9226e40e889a9457017c6234a21931e303c3a48dfa942f11940554a1397fe263a502c9a30cc5243e3a4890e9403305c4fec74900a1037e4c6898f0122037a23dc47f08f6267a4f7cccb19aa218c66e8d19097634d452684d11a92352c4ce8d271a5d06de3d0883f1051011e0db804700c92056027881493870dcc08c43df867a0f7c65640df81be307a4cbc3fb1a7917f64b085fc9213242464b49898d2e37345fe85b092fb09144f5824092ef263c6b381fc898f21cc4b484c692e70e8c5ef8bae8ef72f043bd44b98cc612e44b4ca0119b9156e3f7855a8df709a405a8988815b2634049804d0a2602b437d495d8aee321a4a4c04b0675128612684a087b30c0c1ec493182d209341234903963e0b8247ec303053a0b8216ac2d519ea1f9a1fac49b06e60fc20cac79f032a31da0acc15907e922be101881d1759226e1b5879290cf22bc3438bf487470e8c5ee84ab13de1bb242dc7830ab121264b68483116d0a7e568829e8f5b11f42408b1e8d9f032c02886cf0e921eb2415c6a50cbe2cec593825f1855208656b8bdc9033243420e88e4902b013433648138112091a3fec9930a321ff23e2c6ad08a50da61b48819102a0d12206c9930f8a10323d6cc0d1b991b464c787270da114e604a85390a7626344c7826b12e50e5e1cd89f9072d1e2e4c78c0f0e92305c136477b8d4a2f242558bdf175e19c23b0c6951ba226cc5d741a79426069a0dac69f0d5a27cc32b81b48e7f1a7c35689f308a606d2105c7a1041500b6352802c897333e425c44bb99f212ea263ccf9098d1cee67b84ba8e532df4515470796fa338a381cb49145512be61784ae8d9f30bc6c644b389663012363c4b3180d002e259800a816702cc60246ad8166301a34fc0b3001502fe05f87608d2f02fc4334695817e300a1d1c3a30e7d197e1d18a048c6b21b43bd462d8d3218d22e3c62d12d1060e5108994822f2f3408b4119858a0462035c18300d516e639d88128b5705fc4cb45998c4e1c84383870280a7014c4c945538f6e2bda27eca2d1329134e2a9898e88af0dec6a142fb83960bea163c95f168d012e163804a875f05fc1d7435586da115a079c6a911f900560ab80f28023004400a425586aa0952264c99310ae20aa219c78b16b90e2e3d6869e850f1a541434031806215ac66088410f1a18f44c941b98f1a21042c58976834f27cc0d341b59bca11020d3cc1d0881038e31588fb0f1a237a018c03101c62ebc1f580b3036a038c5d783eb0166069c27781b9034e137439a8c3883732fe46028a6d1c2e0e2c59e8c22836b06e426e84ef036a114c61c8baf07d602cc6038e1707162cf42ae8b4118721a6c34c8930836b2fe46028380834f038c5d783eb0166002c01881a7189e27cc70b8c0507162fe459d81b50d5a0e2c59e87330c822cec058825f036a30ac56186cf09fa157c42d87970b8e16442d541b587162cf43488b4081c7038c0da803087af263c6078749142d06d60598a0507161a5c0598a0507162cf4259855f16762f040ae8dd5131e34b42c883d71325038e018800b01c600c40da8bf90866137439a8c38836b06e426e8c3913fa270a071cc0513e6))))) (q (q (q (ReplayFast.packedGroup 6 0x30e42b589930f5e29840fc80e50896263459e8a2717fa383c093824d081227140c08187026623f414e8303036f06dc16d40e5981e2fe45e08b27175e049c20486ed1b9a2b8c5848b0516760ccc19f85b1103a0a742f2839281c7264c07280e30c56263c43f890d189a1f4446e8c43028208743ce88f910fe20f43e1856b0bf616645dc89330a5e187210eca0f04122632071c0e5132608743e180e30f1a32ca25cca451832191c26c421d97f22c9c4b98c010cbe02cc536878b0d3e135c3948cc119921c1c3de80e5132612e410e8d51099e0ecc68744cf97f225cc600865f016629b43c58cc119921c1c4dc84bb0c2e370c68c8a68843b18ac489879710a618a4532821c8973264c5fc8b2712e6300432f80b314da1e2c34f84d70e52330466487070f7a12e461c80e50c5626cc4c7887f121a35443e58a0f11ba26e459e81410f4212ec26789531a1d133e6c98993133a2914323890d1b46370c5fc8bc1164e34642ec8bc918d236cc6da8a571ab2233c60c8955136e1c745c744b98582264a225c5c7122a1abc419441793461272072c98f024e039420b835500de09340f280591bce045a20bc98f082e264c2258773131a09ac0a889e68897264c20b80e517822c9c5d786ed17f225cc600865f016629b43c5869f09ae1ca46e183b31a1e1b145078cc119921c1c25c8c391b262cf43e58a031aa226e42588d19166d105e16089928667263c135801f004203644f18976858321fc34683070db231da072c127175e263c4c98dc31b26368c0728c39049a1024160846508b2019c18b8209131a2cec3b980351a1e1dcc6608b2d1a4a1f0c5e08b270dda2fe44b98c010cbe02cc536878b0d3e135c394898f0e92303c4ce8adf19961c1c3de844b094a335443184b10b621cec68d89b7099e2ab44f784e7082e12b430142c181ca264c5e08b27175e1bb45fc89731802197c0598a6d0f161a7c26b87291a4a263c12687c310fe2c2c23c8459024e019c18b81d5081230e44af8da3175e370c6c9899d15be332c38387bd14760b0419983310fb600bc431873b155a1b6c43284a10c8234a236dc1d91aa22f7a160cccb133a34946d187c31b26343c25c8aad0582343c3e187cb04d6218c6a889e71a3229a42b08b7115790b064c6844b0abe1dcc4318abd09621b6a104c24d04d638e43f58a19017a03fc14b8bcc81cb3134486899312be21fc3e18127131e18ec2b5830717d61f3c3ce85fb12f209340f2801108b2019c296883d004a1cb4252820915a622a2012c089121a257c43f87c3131a09ac70989450696015463b80250e3e183419f846b07fa039414e83cf05812b7e5fc8a0314422cf425285b0957b20f40ec8c13157a28b201ac459024e019c27c82a115be00d46ba4b8f944212c24fec561173d254e23a824d167e1de41988b589203243420489531b0211e446e86410d750ece23a890087530ea41d9839a8e0b2fe44a88705161227f25bfcd931a1e29ec68c89f31a5e191c5258c6908ce3064614444f97f225cc6008bc1175e1bb42274b5d934612723dec9a310e50a36033883080d72fe459e8c0d17822c9c5d786ed15c626344b98c01182e263c0fc806b051a2d743de4b438f560412599cb9306892bee42986978f5620f4507882d131a15ec71c406b97f22ebc5e08b270dda1a5c4b98c01182e07e4599806a95c7373457d8696952f2fe459389731802303460b8bc115c512be5fc8b2712e6300460b865f016629b413684af152e289a562c089049a384a141cac505052a664c68b3b165a289a367cb3d0d9e032c5a98b5117fa176c2d84a63979a1aea12cc3b9153209645314b37936e292c6348993133a291460c8b3689b3365c26c4b378c8e295a571c44f0e3a014454bcb5d16fd226e1fc8bfd1c1e218444d4a699b26264c692899d14762ab4697864718d2306453449ed8862060a34bcb270d2e37324c4cdbb152d25a61368b3315c501ae5fc8b2712e6300460b806b038a071c4f6896880d72fe44b98c01182e2f0437685b1131201aa4b4c95512d101ae0358b7f03f12b8e13684af051a16c46e64a03931e1d246078bf9164e28846918697956e1a5c4c481c712a91ef65fc8bc103f21ef403549fd9b9a27b469149cf82c60ce226ccbdd09b22f6a065c44f13fa032c57d80be8b1723d431588e4833b162c0ce495b9406266c26089c9139e256a4fec9fd089d0f561ea8ae48f971f0c082460394d6180a227cc0d182e263c02887cb0d9d1136227844d12562d0a4b9c65f12e52a8e1d58d28952f2e545714a8b90ea1352532c5651465256e4ad8bc2948326543e1887f148127765788c8688df27ec23744cb8f56132a22ec45d04ad201e1c888068ba312b46dd8943148a30643238d9709b2369c2e8490993aa27c233cc4f70c9a19e2466c85719490ade42b87ab056d132e4b584ca90bb23d446647398e722174484490381621612121c7ab048522ae6e189428087010c4c98a0e8f831e5c545431593261f0418a485b8abe29922bac575059d20ee3e18bed1451201e1c6898a8087010c54b898c8fa714ac3cc471990761c64625476f91560e222a0c8fb0f1a15023a0c94110fe32d45dc44cb8ede214c40343478e462a8a1a1c2c106860d1c4cf44679b26132a1a0cd9308cd010e4ec8993141e010c0578089131a010c07d898f06822cda09dc13b1205) (q (ReplayFast.packedGroup 6 0x9424d899513d626343c687b716da15b46fa819d004a27ac19683fb093626543db84a1049a049c4c78107148611e40338a46865b009424d86f7132906760ce885b10ae264a0cec025033a265424d898d076a0cb44c943b5833a2654012849b131e08dc4c943478f1a140c3a689af1a56190431b89fd04890cb63c6884115a22dc431e8df50ad2159432083258e9a26ba11bc90d0f1a210470d863d0ad215943a689ac837318ac2a0419d846e34a431b863f037208dc4c6887f1a5634a431f86410c6e06744c78325132508de012849b13d62114187887f121a0fb41ed8151162e330c37b84a10ad626346fa8127049a263c3088961046e22d40338a84846f258423c82370b521712192cc810a860cf43bb88b2833b06746fa430f82aa054c2b4877485d3307c4c68951004e042c1b2873681eb03d4174833e81d314cc2e14025804a283c4c9402581d20c3c012899506e60b141fc8afe86231c442b58d570d462302187c98d061e0094074840513290c3e188802501d226541b9830f121a264c3d98465058e263c2b587111aae386c33582cd16450c460748311004a2654202898c862326341358025011224c2187c02501d22654156c373132e0c3c07383fb024e11940b4824d1095098e315890d0c2216bc1a38674820f1edc46c8503164610c207ac98d020e03d2104cb5316a22ff470785db04121e4c1cb829d123108265fe8d591bf228d44aa41639992058a0b6c76d0bf9058e66a8cdd082d03a60b1898d132620f40744163804a058c1b583fb058a2bfa0b1c025121a058c202816d0d4e09340b48089138a2ed20b6c02502c610144c78169011209ac5944163804a058c4e08169049a28620b1c025131e058c0b4824d011227120b1c26b0a9d044e1d580a481c72ff4609402593260094507898c804b00940b68995197a038c232836d09fa0e94093839681c7264c0b68025132a038c4b58611121a11940938011049a26fc0ea8a1902c62f3469080590fd624ac13781131b5d05b607187270c7600944ca8465132608240b6856b107a18f45d8850111821e7c5ff866b069a182c32e82630e121c4c00789bf0022079437a833b0a5e0164483844c82db08244c980e30ac61c9c012899508ca26340b6853d0aba0db40a187ab10ae20cc5c886a3055908264c980e30ac600944ca8183121a25ac0b6856b107a18f446082cd110608220b6c90d0e4e18ec308867512d6386c4c6853d088615742ca85cf17fe1d3424c8daf06221bc419787be81c7038c4c68993141d038e012898f1326038c0b68ad1064905b6071890d02da18ac47d878d11c10c9613589951c7203b43f580bd139d05b66878025131e2c9c32f8bf9016625cc536869f18021e2c26b8c0f182e26543a484651326370c5e08baf024e1bb40b680e315a2264a0b6cc3915f609340288d5119aa30b403387ab0d8a2b7c692886316fd00d62328409049a00d2071c025131e060c071890d02da2652191c95516c505b61358465024e004412681d50a5a05b43888ac5182a0d2c32c827482db03b40b1816c8307187c4ca40e3804a26541ea899317f22c9c4b98c011b86009432f80b314da1e2c660869f09ae1c0c5e08baf0dda26743d58da30812265409389a3181e305c4c7874908ca364c68786c51aa2283c59e813303f228046648a450c8e093403380e3140630e42b58abd1a4a1c3a071c99d1982370c4bd849d1a321764634846718323494697408d8d521382045c433154500961268993004a0ed4640862b01c6060c232844b00de133c0ea8067065a0164045808d064a0c8a267c12901e721fc48680f31621112e1b68465157e21fc48683a511ba0e5c631812903290a361b68465024e093414643b581c6060c1b68465024e09340f28011072e088402c83a5157d08862048a628307264c012818310fe24344bc8c631471060e012818301c5061e085899e81c7038c01289931c3624342258993004a038c0c38e1b189a1754232887f12c6243430888b5024e09344df840900ce075436b8df90a5a0e6c1da837b06f20eac6198221127d112e4c68a7f0e7a17541aac3ab0885088613787270481061e01280e51325038e0c380e306aa112c071818706aa01bc110444b931a157c61343938ab20f2458c422186aa0db412685b30b6a079402c8bcc81c7264c012896310fe243462684db01c600944c9887f189a386c2ea89630412061a071c98d10ae157c39980e3119a14c46a08344843b23e4315890d001218443e189631902065432486750e461b3429787b910010826308890d137e102410382090c761c9c46480a4830f00944c9821d132600940c3421d931a157c6438c6312f1061e13587c312c632040c3888d086231dc59141878442245c4f386a90ac2358a0c1c87f189a2402072c7c31c3621fc626818281c7386c2ea8498804b264c5fc8b2712e630044c78c0f0e92305c071805118722b445fc8b2712e630046078c17131e1d240718051187207e40c3821d049a15ac4df8201040611940f281270c76264c2048011158a0d2c41e850501ca21fc4af890d189a1f441838bbf0f42145c38f860d0caa11ac01287a90e5a205210ecb2717f2303c4c7874912e6300460b80e300a230e41608992830f2c9c54c413397822c9c5d786ed15c5039641e8bf9164e25cc6008c0f182e263c3a480e300a2) (ReplayFast.packedGroup 6 0x39420482390d75039628087af0b4a160407287f90f9900ae08380a7004a00d43d7863b131a354c2b5883d06221e843cf879d0e621404282898f0bf621541358599047600ac0798333087e111c21b8cbb10fe0e4a079c0f3110a10c429187cd012a142c5e888af03fe08142748111028a104a079c7af0b7e249449c89330429029e43f80a681cb223421885691ac5029e04589a319822c9c32f8bf9032a02cc4b98a6d09de30e46f28703020e1f2c66a8abb10e6354401280351b862cf46008bc11b2630fc20481490116041c486899d13463304593865f17f20654059897314da13bc61c8de50e061f2c66a8abb10e6354401a86171b8630046c98a3901ca041c486802514721e841c489b3011610244ce89a319822c9c32f8bf9032a02cc4b98a6d09de30e46f287030f96335455d88731aa200d430b8dc3167a26346008bc11b2610fc2238437092e12440538d0f0cc62914323816d121a28e43d088f90c56310c4af883d0f8618440048c631902163c63b80f3126617bc0948649072a0e6c33a82a307420e9c39180cd13761ee44d0852f061621ac2ef880482db263c60780d90e92305c5a380511c1e26e438e8d19144234942ec84b11a5e266c63482a481cb36044c78c0f0e92305c02889b90e760ecc6878d190bb231a40724149975e0ecc3388d0f0d9e198c4dc8d190292240459b8a03096105261268127086e004414681e50d76088401d8235045e015407c819281cb052425c40a7965e0a8468b8c5907420eec1d389bb060a083427c8c65193900d60838025006a21fc183890d0c7605045c3895f0f860b0461f879d0f9e111c2fd892f107a029c0938d3d15ca09346f0856f07360a740ea80cd1ab21774296800305aa0d12053c98f0e4e17a201ac08b19822c9c32f8bf9032a02cc4b98a6d09de30e46f28703004a041c43f890d1b862cf44d18c011aa21f2c07280350f8620f40538cd5181e111c4ce8b7b0e922aec60b887300a226e439d81991a1e1f7420489530f42271c26240359b26354404589a3164e197c5fc80b312e629b434f8cc109de30e46f28703020e1f2c66a8abb10e600940538749180203946078c1700a226e439d899d148a191c3e1887f12be368c6e18b3d178205b441e808b13462c9c32f8bf9016625cc5368c391bca330408387cb19aa2aec01280a70e9230040728c0f182e01444dc873b0d3e13bc38188730f8635446e18b3d131a2f0421f80d903a2263407281070f86009421f80d908ca354404589a3164e197c5fc80b312e629b434f8cc109de30e46f287030f96335455d8873014e1d246008c0f182e01444dc873b107a243443f895f1b862cf45e089b30c560504104871d144212c468d803515ca343a0e8cbaf07aa10243768a031a1e12c468c803482db171423c816d1b26022c4d18b270cbe2fe4059897314da1a7c66084ef1bca1c0c66a8abb10e630046078c1700a226e439d899d148a191c4868da31b862cf44c68bc1136618ac0a082090e3a28842588d1b065a2b94687416d975e2b943768a031a1e12c40b641999b2629143238b2712e6300460b80511372368c68c84d1065a36cc6da84b11ab2233c191419581661a7a0b6cd19065900d66c98da3133a176463489b70ba2304c4078529006a0c72072c0250116041c0538c4d0f86243443f895f1c3618442ea88b5125e0cd4640893917960eac0ca87d105620c9c10e88ff05120662053cc4d0f86243443f895f131e039470d86110012175423284970922111c45a892f066a20f4640893917960eac0ca87d102821da409483270e4626141cb839513421ee41e383cd05460d643f3899f0a5a029a0b1c3f9058a0a7418182e4820f264c0b18025093615ac34681070db2358a0b1c993004a2114593808b187235444f583f9058a126c4c6899d1a4a058c1b581070f960a9c0e881d3131a09ac3e589631486116c48b84791266318c36586c90d7632c45d08bbb0eb218ac47685610cfa05b402f41d383a611e458541d38cbe2fe4059897314da37946608cd515761d246008c0f182e014466489b909762ab46348d9313461a7c277870310e628ec323898d054e0dac30b83f9058a2cf45e086bb196226cc44d871d144212c468d8d2f1832365c5ee898913a627244cd87791a1d07460128163020e21144f583f90936263c4b18a4308b6245c23c893318c61aec5dd884d10aa19f4131416d809e19da0b1c02507da257c6d18d25133a00944228b270cbe2fe4059897314da1a7c0458cc109de30e46f287031aa227ac1fc849b167a26346c98c01121a0d1c3a4816d181e305c0288cc90e0e131c51d864715ca343c5008aad18d212b453581070f962dec0b184791a3208246978a271832348c6cb84b115ba256a0b6cc810c2200240b68569164628340e881d3109a19b45e286730e46170449989390c3214bc34787de868f243401288450936263c640816d02aa15a46b1416d8a8605b42f5402b931a00ac462432d9b2617644db8c69183212b46cb8a6b15ba11ba0cecbf90cbe02cc4b98a6d181a300460b898f17822ebc376896919aa2aec2278cc919ba2d7425d408b93260094420832d0f1a18f42b4808b045e09341a3408b876a0674045899508ca17fa045c08b13250f6e320863b1be9022e196878d0ee2022a1dac1b9065b009424d8995065a157c5d38992865b))) (q (q (ReplayFast.packedGroup 6 0x1eac5078a3b01be09e466089b90962067468d814883b721e430581da851b126c565810516d62e8a038c32100e109b62b4863f04d90a264a7868881e709c407941eb8f5620f443a893d190207ac2c786a917762c8c19e855b170904de12687ab107a04dc104809f0a0a20a461987a113c109b627184f10785098e2ea8794842b0df410a415b929e1ed4605410d882a0c6c086410b960a266206fcde902b62b02054c98f04d6120c4278c5b1bb6045c1de8c330126037c60f8c51067e042c0548be884b3159c337425186fa28ba124c29d1bc508ee14d834282f705ec0f3423589ee12da08bc00f022d08be06c8aae844f127c247411997fa0462110c4e5150508762b586af097900b60168972842b0b1451742098ac215ac3bf41f988d60c020dfc98f0e4e21b431d81be83df14ac68441e9986601da0e9c695182d01d631b807483a315842af8a9282db1ee40b641bf921a1da20ccc921061e150a0cac8670735061e21983ab064905b65bc87e482c314842e9415b8ad215944484149955a34bc63484df183237f45358bbd098223444a187c91b7505163778acc82672ffc3684131849a02244e2412f931a215c5434107820e264a073c29d01cd01ae093846500ce01ac54d401f803e264a08cce0f1061007e00f8b4281cf0f3c5834055823e260a012c6a9075d008e20183950736039c1e2833e803f015400f8995004a049c204824d02ba2e04146401f804a015400f8a0f1325007e093815d081209345c0828d0846263402682711326007c1b88118803f007c01181308037006400d87e28233283c4c682710f6e108c08c85690af6159407987590f421e7455389ed06650466507898d04e220f45d085050f4203cc4f0858c821b0ee420081be82130aa416182fc820f1f0c4b18790811b02344c740f3931a013417c805f12e9015602a8a0f132503be6318c6081cb18443998ab881c3019c04c8041171a336a06ec85710b5015602a8992807700ec12689e4817f0574126812708122e0407240bd9b6636d449b81d9079a04240c34057817a015a02ac055017e0d9c2b58500817f01541b3898d004a317404fc24d185501560128055132a027c0ae810c80b3126c02c409f80aa26544c68025024e1024007824d02ba1dfc5c080bb01c9015e05d89091865015604f856b00ae21fc012898d00aa263c13b804d0112264c4af87c30e6220f45d08a0d128a2ec43d0879f10aa03bc02f85fb012a2ee465089330f1e358c05f843b0602243440c846b057a1d3c45b87fd0fb20c9c1978d12817f21fc4af87c30f9e263c27c812f08b2094412483070f5a1e7c3ce8802813f00940ae809e814f24743fd409f80aa263c4c6809f06ce264c6fa8c5c813f01544c7887f004a26340268127081237d4007824d0ac202ec5c08c67013e1e845d0409f8812049c4c787b7013e0c0c14e82ff132603846ec80a6813f17744d58cd30ed5015e02a802510fe027c083856b00ae0d9c3ac89930f3e1b643468bd680af058402b409f82c2263c4c68df50ac2015c1b38a0c80af0fe420e82c507ea263c4c68277009a196c06e89ab0f6e171423c8057024a027c50e84d3072e0b4c04983ed174a02fa02bc98d04ee013427c8a2b0eca02ec05e8227017d0156079856b004a03cc02a89930d4e25e202ac127131a01342328011023204340ad8271049a075402a805701dd04661b38a0c821b11942048127131a02241268435001e2e040ea805501c9041e16284c281e700944c6824d185600944c68127081205741268b81001e158405d80e51b022e82072c24d024e11944ea8d7500ce01ae0358860817f05d41ba8118811710ec06e89b080d704944d2839680b30dcc61a402b931a1024232836d024e0e6c008849709220a342d98259008a30cc085897e804b00945078992804b00ac012898d08122654232836d024e0e6c008824d001e07941d483a505f6114402c833a804b00945a18992804b00945078992804b264c01589950116263400780e5107a343c1268465024e07542968409167a33544d18cc1164e197c5fc80b312e629b460087ab020e022c0158995131a003c072899d19822c9c32f8bf9032a02cc4b98a6d09de268c66a8a311a1e1b14012824d08ca049c0ea8067137e004459e849b121a370c6a884911b46364c035874904d607bc0ff81ed03d20bec19d8c33069601641ed85830cd2223c63b8d251476191c079890d12d6136c593865f016625cc5368de504da30e418882cd057a2ebc05f40f39576198c5568c69095a29ac5de84c111a2250c6dd8c1303120ba2035c08b005626544c6800f01ca343c59e8cd51346330460684af1576198c0798d19137201ac54b83111871041e4c78c0f0f161d241358459182e2aec33180f31a3226e402881f9187229840998a270ad6354c3888b530a0a1e8453988fd01e902fe4aa80be81e7364c0158995004a35440458cc1164e197c5fc8195016625cc53684ef13463354518898d001e039468786c5133a291432387ab049a1194093806708122cf424d8dc30922125c6d18bc10bb231a4256834114d6365c5de8c19098226dc46884b1128636ec6d98937157a304c086856b03121c7461c870481cb102423282a1199a03fa053c7af161500ae0158a0f132500d65ac87788057264c561803500561ebc05380251aa615ac3cf879d0bf6) (ReplayFast.packedGroup 6 0x243451c879d0f4218ac42e8141188623941d4898d131e09ac5a181b90922125c3d58311107a1c5c295800f0cb219440f7859b0ac2086c412834d0c1a1534066898d12ca255c2f18c1f0126004419d40cd819a2634007826b03c617843398c1f0efe0574049818d049606444fa89d50275033606686bd131a1e043af84870732027c43440cd85022012054c9930f56004c42e8a4101522bbc5e78c77021e220408840a9802621744c987ab107a29041d4898f015222144418881043620b4066882d0e2e14ac6898885131a243420480e3002e046423c850f16020e6c24182a30d0e1fbc3f3411995d62a7a054c98f002618ac48680a911c9044670d836d0eda25ac20489c7106e0a8c1e08792821f2bbc41e821b044230da071c185031a2862066c52b12da1fc42878798815320f40e886591505005e28d851917dd004e1d48b3d131a243429580a9134620f40ad89931a4a1eac5a18017179e0b941178cc1002611e44a680cd1b263544687899d19aa2c9c32f8baf07461ab434f8c3909ba28c44388647132a0db408c83331bca2aec3318aad18d207d460c8d2f1b722b642db813705462f043f3854b1016202409c40cd9c360eac1e180cd0e9a235459140cd8d860ef2009c9930152265400980170c221eac0ad84090752263441e800f121a2bac2dd80cd0b6e2652066c011024e35d45b48a9b153e1634583844507fa057c6fc4017815226544c98013168633546a88491092e2674692815b0812364c4d18b27175e0e8c1d48b3d131a343c61c865f131e303c3e2873f1bca28c4438864701c611e408780e308f2263c054899513261eac0ad84090752263441e800f121a14ac0b8834b0aca005c14289d505460a5c3f380cd0676045c5e687ef0fe21fcc17d811d0852184c66d83970d6e219c0f881ee821f08bc6608abb0cc62ab463481f5183234bc6dc8ad90e92049c02881d316a62d445fe81110bb6043c609867f172a368c256836a81c7056c6c980a91aa2343c4c9899d1a4a2d0c66a89a318722c9c5d783a30cbe1cfc51888710c8e1f146f287ab0752263441e800f167a14ac57582d90b7609ec07185b71329038e6d18017045e330455d8663155a31a40fa84ad1832301469783471b72130456c88d10b960d640718348845f1eac07fc78d1646061a00bc409132a0d2c07f401382b60ea44c680a9132a004c00b89e7002230ca00bc9930f56056c20483a9131a02a44ca883d121a14ac137826b04e2263c308896b179e0b9463d8535045e11e44a68947002e0a8c1438e1b075636bc4428883073a086c6ae8731076108be1d4898d04d6263c4c9861112d631ec29a82e5179e09c413787ab107a243429587e505b2202440687f30fea08bc4c987ab0152265441e8aeb02b616da117ce1b115a08bc1d5825d07610a1e23c83a106da0e941ce40178a6a0b943d5890d0fce202c40487f5076218fc31b874d18ee12a2009c3a9131a004c00b82fe850b2eec6cd8c20845f09ac137852b05b215a42b2874d0c22086c1d58d71076a2d2c142834482b721b40ad822f0796086c4c98c3f050d08be0ad894f10da0ea44c680a9132a20f4486898f05121d4461f82bf0f421e5c4c987ab14462bac30482cb0ac2159410d83db1bbe1834512889307fa3614241822e8597253c29587990f56056c4368c21099a21543f987f105961c6c38a86b905aa10a41d542cb929e14ac3cc88090f5621b448682491a260dbc1ca8438857f140c5e54289875226344c7826b129e21b441e890d0a5607444c986970f561e64398880d10aa0c7430a89350df22ce46838d130b4210e415d8aa883eb300c6028347075e130209ccb4f103e09ea054c0a91482264a054c83d10fe0ea42a98c3f0596125c248843f086e111c4c9898d131e09ac6248a9d027221fc486852b12be1d040008289057e0c14427809303ea295405488ac8597154c4c7852b189225040e882cb0e82264a1e2cbe30cd90f0e47288e10f3e1d321dec69316210eee6e78934876b17c434943af91a20d641ba86171b462b3a1d4ca0f13250e9e4348a1f0915097651988d504b90e861b6850e872b181c45c43938d32282a166c8570abe2d0431682cc85ab20344048bb71b8109264a582d481331b841a286050db901062048465024e0264020806704920cfa143c28702b6314a1c4cdfd14d60d1c26088d10f920d6215bcaad068e31a415b84c086d70dac1ac8ad6856f12b41ac88d081170d9c429808a839707040e582b686fb1dec352882086eb36f4455436b9b762eb21accdbb11550d1e6e18bbc8687370c4fd434190e627ca19cc6c513e50cd64398a3a86671a544c8432f9ba22642065c49d1a3500b601680ca81eb03d44c6432d86722652191cbff07bd058e0b187ec842b126c10a41d18ad60742075c95f01d50b061608994863b18ec65e431b881a264a188c8f90e3100b60168760860b003c20484f506750bfe5e6868485f3067451642e9801e16cc19d407d849a34dc5ad807d17990b96488800885ab210c478892885a70a84231840909ea003c28342cd8d362f5a158cbcf055331dc3d58bbb16460cf43ab84b508590a9e322850c854b1e743cf87270ad6304213cc469054233342048de3179a12820cec84116dd05264d18cd5164e2ebc1d1865f17f202cc0d38a3114da379422786e310e635446e1801f133a)) (q (ReplayFast.packedGroup 6 0x44408540f5881215ac386852b107a2944539850511fa03d2085c86d000e15ac4c9870d121a0c1c2a28b87187e2ecc63b88a5112e2284290851d0a220ff404a8c7881d3001c386824910da15ac4c9852b107a1eac528894f0a02373c3f282bb10aa24143dc40dd800e18d44c6407793aa01dc1fe40cd864e18341fe40998c7a20f2023cc690199009e26f8046802727542b9850709d9001e01380070132004a003c993000e2f3c1e58d7d00ad009e0038993179e2204441821b18ee18f441e40139326290400982a1000e18444868bcf004e102416980a91c360ff41d580270026001c4c98a410542102400782d308c613d44868bcf11ba045c1de87a1025236142d38b0706f227540f48d5a8133001c4c987c31876250202bc86d12d630fc5e588f708be1db44498836804f004c15089931482118c204802709ea263400385530132015c054c46306da33641d284508133215c2af832117da141c06e8a0880af263429e8857179e25ac2af890d039a1ccc06587ff1c361d346b884db0131009e4c98007131a215c5e7855f062a009a01fc2351319009e4c684b709ee314a00ac1d906b1001e4c9800710ba00545208027007e263a00ac98d1326283a003c98f132629040548027007e004c4c78993148202a400a81110f560a84003890d004e0fdc0078507009a21b402b82a9050a0d2c281836709461bcc4b68849115a225c3328934807f0574134803e80af21b4486860d17b2225c1fe403f99ae004402b40159326290400982a1007e111c54d8015132502a64c9898d141d00fe013898f04d21852013c0270372004c01382a113262904231862b121a00fc05487a113fe211c56d818f05b502a601f8013004e2174054899314822214074403f9326004c4c78a41004e217405488851102220c10d810f0e2e20fc085863d06ce1e8463b834b0a42058450d803f131a09ac150846308120b4c18281b113ee0a6427c82f104b502a64c7810f131a02a4009802710ba0a844c98a410e2e18ac48688dd02821e843ce813b021e263400989931482009c315890d11ba1e743d0885d028202a44c781190ac2086c30681390a99046641f810f0026264c013862b121a2374472885d028202a44c7811906ce047209dc4eb03de158410d860d0a9a04e613582a1001e0a44169811107fa04e42d38b0713aa01de03b8d5a827306140c68a5e823b1e844c6826b0542290423187170c56243400782910cb21944169811102c216742d18c770a5a183433083fd0ce629340278a368233264c5208013004e2174087862b172e26344c7890d17da20fc4728717001e19642ce852d0cc22754572410f804e264c520801310ae157c087888302321e845ce88268233220c085888510ba03a2087c9930abe004c01382a1131e1c5c315890d11ca237462181410f42043c47c855f10ae1c5c315890d107e2e5c5b98527107618343b183fd0c9a19ec46585a304260b5a087c4eb03dd03a620489d7031e169a054c027132618ac486887f189a23743ce874080eb2434436858a804f264c08b89931482004c23184090542263c03a8027110a220c4408981043602a417c886514b2042a013c9931482102400984630542046427a898f021e263403a8111001e09ac4868c3f01d2125c054829110ca1e84161857311ba30cc0498637004e2ecc58141178f1a06742b28569064a1d3431b88f70f46117a085c83f16e502a66608c39175e043c4c68b3d0216004c4c9898f1482045c66a8ad90232364c03a81111b46268c6a882551a4a2674054411788121e5c42980e31596220c440874d0756086c5b98bf3107e0baa085cbc1164e1bb44b985cb156e042a054cb270cbe25cc39f87c51bca33043818cd515760cd43238bc1181e263c5878117155a36cc6da893712a231a41e686eb159202a40fa41198026263c4c98a41021e263403a8111121a21b461f81190f42122447b86371146225c22f83fd0696184c17d85728233264c4c78a41021e2634436801300ea0444007840905422434038812713aa0e7c1fe861305f6141c031833b0556212208bcb0f0682191c533899d056d03a6204826b0fd6275419682fb023a03a2088ca2906fe0c8408b407593262904009846308120a844c7810f131a243443f801505a613d403a8993189a1e743a0407591ba190403a844715c901d60078409054209ac12a81d10fd621f4132863d0ae611f42408b1f0eb90056626890d154a01d43508cb518ee00544518b3082172f0459386ed12e6303c5f085cb0216074a087c993141d03a6309839f07f9038e61f87c10c6e1892066c4df1832011e1c48046819726342e480e8815330641db8d2f0962032a023cd9303e9004e48680130c56264c0238aef179e31dc5a4810e808f264c054801303720ea44c780cd107a2204441821b04421d341a58a410c7a23543d08a83007e14ac50d87ab050a213442a8367110a263413583110e2e18ac48684090ca6193c47e80e3128e04441a88607008e231c311835b0d6a0c2c21482110fe62fda023c98d0a5605b42f182bb102a19d412d8046822320f431e87a1150600fc20488fd0c9e263400787170a56344c50d826b0f56146400b87e702460474151833b145a084419f809119be096c453804f05e219cc4d4843d14a9038e41e87ab14822bac54f40cd932629040548c3f0026) (ReplayFast.packedGroup 6 0x2654013800b014a06d432b8de50e52027a005c0f51a4a264c0218bc1167a1dec0058baf0ce2005c0418c39065e37942208729013d02965e9836d131a02c4204825304d602bc0be8244813f364c6a8899d1a1e21c432389a30f562f3c5a18cd514f62ab463481f5183234bc6dc8ad901fe3302013c9a31a4a264c3d5808300860b945e08b3d0ef603d44b5802717a62f5455b8ac90d161a3c3ad8519109a2de43e9402780162ebc59e8671002e30e41978de508821ca46d18d0f168608dc66a8cc114f62b646dc802681172654129898d0162102401e808b06da119400885b7024e15445fd8621165e0a741cd826704e601e428983b9195e034a045c993131a010c4ca80f504a62c943d580b1081200f470d890d0c2225ac045809f08ca049c2a8819304de2d2c63d80a515f220143fb88850329042e07e80f281eb264c041890d01e9040e079833e81eb2bbc5e78c77051e2f3c41e821b1175009e6978d0f1aa20ce45258027183230a2041c9950936020c1c1838507de3242079c039061217e2041c99509360b1404183ff02d20fc41958d15052e12fa041c0831326263c3a58a0f1319020e188899300860b9431587ab132a126c4b58611121a020c079898d016215441378b4b18f6122c33a875b0a6a1a04426867d0cf61b7c3aa836881e725ac3d5873310ae072c14f40e38af62e9c4c640e184a602c4135807b048a167c3208001135e220c06dc21b0339035e315890d074d02ee3258670813f19040fd408b9c3226344c7896b0c2214d463d89e681071c8c30d405f9326001c0418a410e6a017c202898c8107263c4c98a41000e126c02f898d00fb001c0b48131008101c612681691026153a02fc993141d011e1378114808309340b48a18807720f43db84a6806b21b41528c08805b0c74559400b8d8e002a00bc37d0d8d001e00387a1023a264a003c071000e007c00b8995132625e463186ab0d52015a00bc007005a11a400b8071003e217403e831f052a0de4213402d800e20f400b801f10ba09344c987ab08ca04443208d36802f001c00f885d002d006e41e87ab1059005e0388993002e00b42b580e1000e007c436883d0a0a042c2368a0f0a02183c3518ce702521d0c0204017805a01c4003801f10da296c1838c3f0f3a00ec01680710ad6001c00f886d187e0c1c3ce866b0e122ffc31d890d0c22038439388e900362fac52d8b8b13260b941598017006a0ff40c5883f112a21340ed8b728077265410c8af5113e145a016c01b01c201c4003801f049a264c4b5803b04e20574016899512f21f0c6318a5f162a03d42b68759190e18f423c8765107e13e4171829505362aac619402d805a00ec4c980e104e2185424b824d0412006c12a883d026e1414087403b932601c4003801f007626544bc86ab0d52318c02b403b800e30e4016801f10da30fc070801b08d2264c12680710f5604743ce82631a4a00ec6d18d3f029211ac2c989bb0542040a01dc007049a0dfc13c808303c900b64c98007003e21b4071401b8036001c42e801e803720f4003801f00e20384436802d0ad600ec4c9896b0f561214282846d041e14042f9860f003622c4599800300831eac026808904e201b402f84f9067e022c06d83008037038400d808901e500ee016883d00e2001c00f886d14b60c1c31d8727187e1e7455989930ac61eac63b83230be6227c21c402d81c2001c41e801f00e22854007824d005a0134138809f0412185405d8491092e264c5078c5d0c7a14143cf8465137e00ec3b2820d067e082c21d829d02e2035a016cd51164e197c0038bf901662ebc1d18a6d187237940d380e1134620f400f8071142a343c4368bc10dda264c4b5899d141e1eac59e8119051a07ac08b8cd5185a330455d866311b600b4003801f00e2285412680470c820102023c993000e007c0388a150f5620f4088402d9b4615e415c8999166600b45648ad904fa36e425885d9136e011a08ec007003e21b41c582be8233001c00f8071142a20f44c987ab01c20c74088c24d03ca14b41dd410f800e11a4038801f10da34fc0eb81f8821701c42b18007003e103c153890b12d621b447288dd0f3620bc191860f15cd03d642f8c2a81c3264c507898c81bb13e448e40cd921a0d52013cc69004d026642a822480e3001c4c98071003e0e2c43682be80e3001c00f885d0f42001c4c7824d13261e343cb879d081201c423a8b3f006a0cc2038c007024e09342048b4d003e21b441e87ab0bae378423281e50406080429684f90776190431b83ab0082128410d834b0af20cfc07089d5053a263408189d107cd005e038800f06fe27a41744007800e1cd400b407799062efa00bc0070c76001c00b86990d36264c003856b18ee18f441e4017931e264c00380890ad6067452080dd081224345a0898d001e005c15082d30132220c22b860d17ca04a43d085a716aa2c1c1488076813303740038b41131a264c520801708c60a84007890d0e1a34ec13780890ad6067420480e9013206c43d080f4802f001c5a0898d001e1c3469d87210e5e24341378993011215ac0ce8409148214ac41e87ab1a2618f439887a101ea0d44091851b002e2de4442836d01d2033448240e9911e293c4ea40dd800e1cd4003863b10da001c06e86990d3631dc18340dd800e264c520870d131e037434e8d3b01d2)))) (q (q (q (ReplayFast.packedGroup 6 0x45e3e18994822b093c4814111931e181437486d2821f05ac313823e820704bc70141018af615dc11f40ff8af615ac11f40f98af615dc48f40f593262024428854881e7264c48682c7074e145456a40e9801628445e640e7931e29fc217817717fd0396137872d0aa103861038145131d0356405898f028a1acc28c40c5996e2a8205dc083024a0e5a057c18901c902a65a5898e80ef062403b40a58af615dc4be40a18016017a04ec09d0f0d027e4b189928137093c5e683d2813302c443d409784de1c9c4be409388ca2842041c09b0141007e02f801e80f7017c00f89931c3a051a03bc9930f5620f402f801f038a071c599407395d2264a037c25f007a29e2032c1c900c9015e42b855f146500a63968515074e00a2005c00b0062249c4c94043893605ea018c00b00621e7c3ce8741132500c64c980571a2a00c400587b715ee263c4a08253121a21fc5dc80430d4223745e586410002206c122826b141e263202bc03100161edc57b898f121a21fc51c89930087126c67e891b131a15ec64340319482264a00ac88b111a23644ee401387f20b1414b800f05de262a007c06f052e0b22005c00b001e15dc4c988570c5a0b342cb8b72801f263400a83570016265431d890d006201ec0578043001e217443688e909122fac4de803d04a6015c039400f931a00544ca803100f609ac1ab82a108c6003c021800b045204fc00a400f9a2a00f400784090ae6004c17389d503620bb2039cb59012d010e4c6803119fa2652018c00b0e6a263a013c7ab041d005600589930f560054386809e802b002c00a808304a6009c0aa817102fe1a6430688830d7e106411c8182804f002c4c987ab0062010c01384091a2a002c4c987ab010600c405780c51bd226341358089132a0054241834b08ee22f40394043977e31dc59140278106002c31d8031015e243400a899510ba0db40218b830126002c0188043004e020c4c6826b0c76264c05480af0112265400a848306961a6c23b8a7d012a14e44c38c1f0f8e07cc2b9807681270f0c63b840b0b9a16b45a3407781fa2a9a039c573012a0f6460f87c70a25010e2bf857d17ce01da018c015132a126c1628250802b00f4021890d001618ec04c8015131a15dc39689930f56027c10788570a4a0c6451f883f01aa15d41e187a10f3a31dc46a840b05ba073c15e84570546146436087e8802b264c507809313261eac005863b002a364c4a785ed10da296c37c88a3152a1fa200ac0730812010c5e08baf07d6264c05d84ab0d8e002c049872708a61eac04180a5015e03146f48cc119aa00c44d18a31133a343c6928871121a368c31d8d510c8e03841ec8b5f16362aec3318aad18d212b45358347107a130428288d10b5a0052049c00b13261eac386809281c31eac3d08ddc818b00f41298043121a18ec2bf857d0dfe1c045f3818707862efc51283070c1a339c3d0867502520f6439281c3067d02f601e840907b20a740db40a58c7602a44c94099932a020c67e898d141e264a039c00b0e16010c486863b014a02f40528993001618ec041870b004e08a413587ab013e02bc04986ff0dfa1c8404c831104a600f420480c50472354c41e852b0e621e843cf879d0a0a05b41ec85ad18860cfc441812304b2067c04a807303f9031642e800b0c76020c4ca870b0f56024c37f872101320c446a9883d0a561cc43cf816d18861d341a58011062502f64c685770f7e1a6434d83c3177e2bcc27b864d19a1024e31d8092815308ac24640a580161c2c67680a5010633f44ca40a5931a264c04fc5770f7e215c29286990aea2f5a049c3931a75022e5b38be71bd1020e4c78735001501e61ae840709221172013c7270d22281c2be857f15de2efa011c7ab0949002e04180230016263c4c98995004e263442b885b027d015e4368357179a2df449640238046020c4c98bcf1afa0f2c02b402781c204fa011c9930046264c0058083027e26541698409054202a411b4023941e263200bc78d1521002e4c98a0f002e264c0058083131a02c4129898f04d6091432087ab129e24d44518a22802f2654005898f010630e40218bc11326005c5d7825308120fac05d84ab0046172c584801107a634c409384650c822f3403c8b99053a039c5ab8a9b110a24341fe860d01d1008e61c8017175e0fac00580431782264c04180bb09561cfc36384531bca1ca43d5899d1b26343c6a8802313262d0a011ccd5134629ec46d86471a4a2ab463481f5183234bc6dc8ad919821e342818b23030d005e4c98a0f1a4a020c021862b13261eac4ce8d930016263c6878c39132a35445e0898d167a02c413586a50ef6005c39f845304a600f42048e391bca091424b8491030220f42958b4319aa30b44d180af10e224340dc864719822aec3318aad18d237743d088fd00462e541a384c111a20d642568da3004e01462898102804f0db43c1878505461f82011c0bd01e60762005c99300160f2c158400b8016283c4c9400b81ea2ebc3738c39132a010c5e08b3d0ef619c44c982e50116002c028802317a62f5455b8ac90d161a3c28c87ab12d61d6c4268b790fa5008e2488497131a02c4204803d04a6362c60684650022049c13580af0b3e064c04982f300f2307c07c844503be040401180c4801703d4692899300862f0459e80170ef62ebc1f580831872) (ReplayFast.packedGroup 6 0x7a002c0050e8d018e00280628137026c00f414f801630f20a1c00b147904f6005876a8277002c42c4139801626fa095c00b1561008e01189928167002c5fc80b3096620ac5e0412794ce047c1ac805f824e1302005c00b00bd049e5e1800511a101260248994808f011c4ca404380862652077c0ef1329027e04f8994823f00141a3410f844e2652083c1071329040e002818281ff34a44ca40ed8f122652064c0050191039e659899481cb321c4ca40e39902265206ac51f1329032e2aa8994817717544ca40b7800a1152056c8871329029e354899481471aac4ca407b800a160a034c88d13290096012899280cf059455a4049800a1edc4c9821d113100fe00388e711ba19045bb40259a4a26746ca4009810a11a41278a77016201a2002c005001202340234009800a001c0a48993009204c405188fb081601ec4c680b1049e312423287a111aa0f64004800d009a0244289806d0e5601741b3833f09f2000c01c898b14de27dc1518297107e29c401f8095131a001c1a580ad0a1231dc4c78557004a04ea01fc94902e60d3470881148013001400380a3081605244c98049026223ec3d083d911aa234c03d898d011a02c41278465001203f428980ab0176263c1b68447013e318c05b4009800a0524232800700f626340588993009204c405188d500ce102c47d87a107b2234c046824f1892049c5588a3d03aa14b40048005000e05241278465147a01ec4c680b11326012409880a311aa019c20588fb0f420f6403c889d04d602ac01f85ad03fe081427c8c1f02160d4c1b38365133e0254095813d0a8d00264c7809f0b1e318c0048933014e1b5c4c788d511a623e420584651012202c6aa863901aa0db41df8baa814f029c19f80bb06da111c05b4091849e119404840b7996e1da2053c039061229bc4c5883f17ed019e003824f10b2019c4c7812918c632042d58c768147001404687d0812302ec1b08b5a809300140468875000e012468a88f5121a2392024c00510ea052403d898d011a001c03c824f08ca0244051840b13f210041e4838d1276237c51e82f500ce02dc4c7889d03fe081427c804906ca0d8c6578c70814700140a4808d01222d8449e8007049e312423280a3107e0d5c04383d913160c2405581eb131d028e0028149011a2d84003824f08ca029c3d080b707b2263c05580a306122cd2053c875000e2a2c46f8d310272066a048c0050292001c0498572810f0a8c1c88086811b001c127800e80f7283c4c940558f3a31dc71287d70a6d011e43f82b4807f00140a48007049e003c42c8465113a13e4537803910fe2434055814107b100c612783d31a2a04c4049840902ce15cc051400f800e190431583d2800b001424d8373186900164c9803f003e01ec071807b0f86003c4c78055007e007c023803106e6119405d83f909360ab4127810f001e263c65b807b013e0854308890d0aaa19d4341810b011a263c3728611013e001414e8283073a248c1e788b4811b0cfc1a781991b5d01564c6808d00aa1aac4ed407b807e011c232801f00620ab41278373001e263c04f849b07f202ec03d8923012232dc08780a7042a0b141ec8611121a36bc33a834f0d060142053c49b007e007c007898f00f6024465b87c3131a14f442b855f0b7a16444164091816215ec4c68c63190d01ee3e1803f003e003c4c7809f00f602c42bd898d0e6614f45408857051501ee01f8047003e00c4156849b0c56003c4c78cb7042a208a02ac00f14fd011e01f801f001e263c0058c6b055900fe007898f093605a41268047007e039a023c99300f621fc07f821500e201044868046807f003c4c78c6b093607dc4c980410f86003c4c9898f131a1ccc42b853d062a2bc401f8b20802b013404a809109f210ec0534013852e262a007c00f131a09ac24d8070801f003c24d807d0936004c04480151261004e007899310ae157c06587c3042a007c437895f1626126c0b480ed04de050c081890d0c0e2ea2007c373049e126c0078ceb0026126c00a89308027312424d80e5049e08fc073816b0a2a015448683a6801f022405889cd01ce15ec10a849b1892047c0098001047a264c0b58857029e003c167833c823f02c4127849b139a047a007c99312be1324235800e829f264c4af8c49094a18344448b130cf624343b141498016017a0a2c6d502b104f63d0846b0f4e26ea08fc013029102de631879481471194005813910b222746eb4081828a263202ac99310ae010e57089928027004c05a8043058a126c05b80b5102e08b400a80131922002c1fc8465023e28f41fa805503c2028c040814f0279004e1fc82c5016e02d440b822d09360fc405b80b5102e054400940e7849e05a41e9407b931e1a9c04f801f042a06fa00ac993046209bc24d815b0f6e08c424d820f002a257446b80e70c8609bc42b87b7195201ec11182310466126c675837308ca03cc1e940e7931e027c5c487d51386039a0adc98d04d609c44c786a70c76079c411414992fa08f40bc881a828f26542a18b0a828b03f45ba413f98be265209dc9930a3209fc1a24139849e0e3c1c8829705ea0cea09bc26f0e4e2a22098c0930137004404d412f90fe2652091ca5d083e11ac461823a81c702c40714119800e23ec3c689670c6618bc6778119131904762bd857704890466318816b0229)) (q (ReplayFast.packedGroup 6 0x386c191879f0f562c8a00bc00b00021194003824f00260bd409480b5001e00640988009002a184448681ab04ea005c24b8241196e264c70d832302aa1e7c61f857f003a24ac2e6805b0869005e4868007001600040988015049e004c05a8009035609d42058017035a06840d7800f005e00340488099004a1e8446e874d13261eac5914025800e0bf41ec899308d625ac3d58053131a042c2fb40138016001c1278001001e04c40178009001a00544868025035e06b40b781730ae6046400989d508ca125c06480b70172052c17b40138132004c20583c2804b002c00380010262002400a890d005608a404482750816009400689d5001602441278271048e125c04c80130bea2da46b2829d03460142012c98d062a2434003800b000204c400a802b04ea0224393824f001e00243088025003a29d435182d1132500ae0038009001a00044ea800b08ca006409880150c2204544c68733015e0c5401280f9019208f405b899300461eec134896d039a14f442b8c41100a1d341578666804b001c127800f121a125c0dc82750132102c00e834d002715cc0098948803b0cf433c84608037002c04980be8003000470e89928003001c00080b5001221740ae803d10da005448683ab144a065c1f081a50efa30fc1914001801221740ae8007007a005448680010f3e1e7463b8ddf0756102c47888eb032e0f840dd81a503b604544c689930f5625ac003824f0c2224343998739078a047409a84f3004614f4186880501ea2a32000c00710da24340008007049e046c01f4001929200045e54009800e093c00a8611121a264c4b58019001e006c00e898d016200aa002c007016200646d18993133a34946a8800b049e2aec0b2864715b22c3c5568c69095a049c5358db31b6a017c1e883cf06ea144c56780251b72343c042812b06ae2cac004808f070e06cc0198063087a001200ac9930c2225ac00a8007049e006e00c8afd112e003c49a4015802a26342b888570035005600a80070c222434058808d005500561a58007002a0cdc025804d022a02c413881af02de15442b98497013210ec48e8a5280970054232853b12d618444c687330ae2215c0e586d315da038409e401580c2283c13b804d0142001c232889d0696005410181ed13960d9c529804b0ae60dec4f8404b809a012c06e4015800e09dc02680a108ca227429d87b112d60d2c4ef8573009600544e5836714a6152402e891c80c3283c4c6405d9022112427c404b800e06a40d7810b022a15f40304037806e03f4032402f80ba18ac3cb8611121a2b1c470888113260c6c025896b0f56132c27d802f106a13fc4068d5480bb1e5c02e886d06ee0c6c5e3405d800e0524098402b801611941278011026203a455a86830cea09bc3938244803b03343a6890d0e66264c18a802302250066003809b003203f403540199326283c015801d017a052404d80070162020412789930f56119400c80ab02a620f403d801a80330524036801d0136023400380b1010204c4127836d168a264c3d58465131e0174040809b003200ac00e80bd06da2d144c987ab107a01e403d882d06ce23b43d0863c80bb0cfc1a7805d183e09bc4b5890d0c222c745a58815100a0d9c07b407b800e161c3f382a30b6d00ae03681490136023400380b1010204c44c9880b101e2034404867b141e01ec4c98081141e00ac081407b8f56263c4b5890d0c2219d4339826f1aaa013c3b780f080f3264c5a1406d9326283c0a4836d01022d1400e84651326026c02680c7067e001c08581bd021a02c404a809900f21eac036872b06c611ec03d805b020a021a063c0070162093c3d5805d107a087c395401d803a01ae0a4836d0102001c127806a817b02041d9409b9326283c4c64095892e11fc05b4081817a001c12780810f1a1e840a48465012a0264403809b03a902f64c98a0f1319026e06880cf14dd026603c8465041a050c215814e812b09cc24b847f07e5021e2118109010d020641e8080810f0dc44a44081800e093c04089930f56052423280950136125c04688df09aa102c45080870131026e0038081012a264c3d5824f02921194007809b081623da04dc09b010e2284471409b800e05241b68465016e11fc42e809980f234540498139007a15cc10682e0812b21dc43c8993043618f2040c8f31326023446f87a510f2036a01cc0071326267469284251a1e21c43238127095a31a45028aac804f009c3d08098804f1eac6f48309007229bc41f80270c7a2ec4282879f01120ca4040898f012a25ac308813281331eac6a9408f810a0d5c0694061817a0562010c019004205644c78061009e01340af40618ad603ec507883d0a0a03dc04c80210032097c2b5807f01f60124507815902ce1e744c7879f17fe20f42828061011e052423680c708e609bc4ac81dd013604a40ed4099807a02620b3c7ab1aa5059619a899c82c3263c607890e82a31e740a880ee82a70d9c42b832882a305c40a9815082b7056405ec9930f56056c3c680bc82bf18ec1af415b82b61eac4c9415b907a20a20acc0490292093c50b4027907e009a037c06f132d055e0b483d2823f20f421040bd860602f2066c15702a6033202fc05f023e0d0a015c00b005501ce039801e817f002c05f4151813e25ba04cc24f013103be04f80ee815f07040574035806a) (ReplayFast.packedGroup 5 0x440b4898f0c2200d464a8008802f264c08f400d8002126c18e8005001a21b44c980190af2005c27c834f003625b44b580d8803700740394017800a00344368993003215e4000849b0042008c3b38a490eda006c1a28025000a01dc000834f07d20034436890d0c220004208841b0936005c006840516ca0954044860102460cfa012c07d131d008e000849b13260014006886d1a7e01f44c74021800a000424d800d10da0b144c989bb08d634fc03e898e803b126c00880a900e1006e000800d04da10140088a13037d006610a8000800b006400d8001080a00f412f83ff0ad6005c4c9800d029211941ec8027142e0cfc4c78005075a11b200dc2c5000100664c980010042101200bc993001a005c24d87ab01bd005e00c8017131a1014000401993261eac4c98857049a00040b481011369005e5688992802b20fc41c81628023126c1358070801f011401b400d8292007c006809300020dcc037400d93262d0c00089930f56003c232801f06e60b14008849b00b203ac315800d06e6004424d80590c56264c3d58465003e0fa4667823d131a09bc42b80f2801b00544c6874b0162263c062897d012e00b4027800d163a1d6c04c8b9a802b01640a48993093603ac16283f906e61eac0078465003e215c01180d7002e1d141378733000602944c7824307b2285a008c14913b2264c00f890d093603ac00a898d0032263c30880090d060044049806680330fe4162801f13261eac04583d9001e052450b856b004d005e31580f2802b264c3d586270051003e127801e801b12540a680b6800f0fe41ec400584be048404e8192800300044c68a0f132500064c980010ad60012000c0050002263c003802702b5001600580151872002c000800f000e02c405983811bca005c66a8bf9001a264c00d81610dc62f041eb84d7185a263c6a88d93027600642328da3113a0c5c00285e702a6076401c40059982001200dc64b0ef5005e5a18992801b02840078015000e003400d4015801e00044c7890d000e01d43a88030801f003c1278006801f003c1608992801f0054003800b0002005c4c6800f131e011c3d0890d117e05046ea813b1326315c585847908b213e44c5829701d1005e5078992802b003c07f401389f2083435840018002001c12788bf121a360400788dc801318ec393867480030054003824f0016002400980b50002119417a8129002e0074012858513260c543d588570aea0c8a012c131015e04dc486827511f223bc39c80071326008c18a896b0f5614f442b81cd100a03d419186fb0221007600b800b08ca001c127801305ea04a405a8019001200544c685851326))) (q (q (ReplayFast.packedGroup 4 0x343088019121a19d454780211325003600f82c50012001c01a80490162093c4be82730926004c01e8023067e0114162898f009a0074006801100ca18442c48c771605008e00f83f9058a262c15180490162093c4be827304ce002c03f89a7042e32bc20889bb08d601944c7804d13260094029804f00460074591801a807b007c1fc82c500120124058824f12fa09cc01a8493002600f416f4013803e002c1278012806b0124020402b803e093c0ab40098012263c032803f006a264a004c065131e01343c6802b001100d6008800d00361d4c01a4065802e264a030c47104ad00be00f80010e96018200fc993003e00ba031c0050a7d0126002804880c30014024405f800a01a202ec005117d016e0028150808700140214059800a051a029c005025d0146002813e809f0014077404d800a027a01dc00500762652025c005021d011e0028106807f00141878994807300145bd4037800a2c2a01ac00501d900ce0028978806300144b8402f800a175a016c005142900ae00280e6805300140724027800a290a012c00501c5008e00280d480430014065401d800a245a00dc0050175006600280ac802f001408b4011800a029a006c005014500264928005932600144c68a0e800b001402c8000800b005c0068005121a00041ff8405049a) (ReplayFast.packedGroup 3 0x159402e89930012007c00283030612002c12780ab08f200da004c00513261e840318033007209842dc802f131a1f5442b882c800b263c0328009131a003c008805f1326011c014800500aa2652008c009131a003c032898f00b600a44c9400f8012157c4c64009803e002405880650016093c4c78049005a049402e802708f2020c000800f07ba0fbc1cd400f847e0fb41cb40098002007c024800902ea0452006c01f06ba0182004c0090076263c0158065009a18a42b2800d001200ec2b2817f0096264a006c01b00a1002600f82c50012001c024802b0162093c4c7809712fa09cc01a8493002600f4011833f001e)) (q (ReplayFast.packedGroup 2 0x4ec001841b08221e84005824f07f20f943c683e907c600340a2823f134e030c0608163194604b440d40038f3e002463b878d0f42001400f89930092002c02c803108f20a4c44e80030e960002001c98d0002007c002899310ae012409d824f000e00ac00a833f105a000c2bd80a500862c341378b1c8013) (ReplayFast.packedGroup 1 0x1000a007c024874b131a000c02b89928007000c00b899280070004002801f0092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880082000000000800020000000000000200440a0000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880082000000000800020000000000000200440a0000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880082000000000800020000000000000200440a0000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 90, 101, 157, 175, 213, 219, 231, 235, 250] 0x4000880082000000000800020000000000000200440a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
