import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c69897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842c851) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746a89d)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3a473867)) (.fork (leaf 0x11218f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1111a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121812)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba15426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x10c16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844f891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xee19c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10c145) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122894)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12581a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4780f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba354698c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x107145) (leaf 0x6704e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x109147) (leaf 0x14620c11803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23346584d)) (.fork (leaf 0x104169) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b232463889)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104147) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10c177) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x121892)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346588d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b45282d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11a804)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc4581300)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x104177) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8a1)) (.fork (leaf 0x112a23) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x109145) (leaf 0x6a054)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac738e3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x102175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xee19c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0xde1a433863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a169) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c436869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c244)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b740fb439195621b6c396438f904a23e21c6c90116ca23fa0dcc1b915610e2e4c3898903ed0e1620783818a3613ba1bfc51f151e2aca1bbc90906ed0df61f283cb06f70dbc1b881e086d30da446c8377921a07ea1bacab10e6e2d54398436d9126225c0fb436b956608dc581823286d323540ca88d886c70d9c1b181e086c30db41b581e086bf0cf41a181f886bb3d4c7b142998532365a1adc2991b290d6614c8d9286af0a646c8434f8532363a12bc257195d0cc612b8cac8657095c655432984ae32a2192c257194d09b61368ca0864709b464f432184da327218fc26d19350c6e1368c9884e309c4641431984e23202189c27118fd0bbe1388c7c85c709c463d42e1801631ca16fc28f18410b761478c1e85b70a3c60e42d9851e306a16bc26f17fd0a0e1418bee85ab0a0c5f64287850e2f82148c28717bd09765e8829104ba2f0a169c291177d0b1e55582c685572a9c1554143954e050a168c3dd07950b3e55884af058b1b5439a42b78e761b0c38942b58d321a6c56342ad9032273c4cc42a59032273c421407d80fa0782151cda9105236aa14ccd8b0002363214bc88711162b1a0dac1b515610a565108ab100ca2ad2144c98b131a07da140cbf717f2178a138cc77040a31e2136cc95192e05763718ab102ba2acc372425b990a2bf464342579946087c652425198ca318c57b8c3a81ff03fc627400b8016317c627825300160a2c1478c5f04a230446108c3300160a3c1378c5f04a231846238c49187630bc60f8295181d094e6128af5184d09466278c0715da3022005c29704ae0a3c611828b182a0a24602828317ea0a04129825b04da09c4128800b1ec23d7c5c2400b80162e4a128c251174109c61388baa84db09b45dc425b84b62f22129c25317b10a061408be684af0a3c145826f05060a1c61b8c39184e30846088c13181230045f78be10532097412b8bc117862ef45d880e5175d0a665e8866717990a5e147828b04de312c6268c3b052630cc6108c13052b2ffc5fb8ae717f10a4e61d8c2515e2309a148c291175a07f45d7429184ae2ec2147cc17040e3062145c26f0512300a137c28b051e09bc12e825717a62f545e68bc117862ef45d880e3175d0a3e1438be285170a0c5f8428985120a1c1408be485130a0c5f9428797b6000c5ee428397d207fc5f5428184a609bc5eb425384b6094c5e3425b84da096c5db426d84e209b45d4427184e20a047af8f5d17050a060058b9084e309445cf426f84a609745e2425384b6094c5da425b84da096c5d3426d84da09bc7ae8f5b170109be0058b8e84db09445ce425d84a6095c5d9425384b6094c5d2425b84b609747ad8f5916fd09760058b8c84b709445cd425784a62e8c12b825b1eae3d545bd425b80162e2212bc251172d094e12982571eb23d5c5be425780162e2a129cb9904a32aac5ca400b954e2e1a004c009166a002a125c0091666002a123c0091662002a122c009165e002a116c0091652002a003c009162e002a002c00515ae001a10fc00515aa001a103c00515a6001a001c00515a2001a000c001159e000a102c001159a000a0ffc0011596000a0fec0011592000a0fdcaad15522b0a0fccaab154e2b020fbcaa9155a2afa0f0caa715562af20eeca910015076651b800a83ab28d400541d39466002a0e7ca31001506ce517800a8363210400341af907e001a0d6c83d000d06a641d8006832b20e40034193906e001a0c8c835000d063e4198006831b20c4003418b905e001a0c4c8090005061e4028002830b200c00141739002000a0b8c7fd000505be37e800682db1bec003416b8df2001a0b4c6f7000d059e37a800682cb1bc400341638dde001a0b0c6ed000d057e35a800282a31ac4001414d8d5e000a0a2c6ad000504e63558002826b181c00341338c0a001a098c603000d04be3008006825b17fc00341278bfa001a092c5fb000d048e2fc80068243172c001411f8b8e000a08ec5c50005046e2e08002823316f400341178b76001a089c5b9000d043e2db8006821716d400341078b66001a082c5b1000d040e2d78006820316b400340fd8b56001a07dc57d000503ae2bd800281cf15e400140e58aee000a071c5750005038600385730009037e00385710009032e003856f00090326003856d0009031e003856b0009031600385690009030e0018565000103060018563000102fe0018561000102f6001855f000102ee001855d000102e6001855b000102de2a68008816b14c400440b389820022058c2d7000902be1688004815b0b3c00240a3852e000204dc2950001022e149800081130a3c000408785120022042c16d0009020e0b580048103059c002407f82c6001203ec135000101ee099800080f304c400040778196001203ac0c7000901ce062800480e3030c002406f81820012036c0bd000901ae05c800480d302240004063810e000202bc08500010136041800080970204000403780ea001201ac073000900ce0348004806300dc000402f806a0002016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x307c61a8c4701fe316a16bc2d7185e0b841288c4285bb0b8412882dd188e31740058c7489af32c465d425b999e333426b8cbd04b632fa26bc283191e0c8c1988319996232e2141c31909ae0b6c62e828305ba312226bcc7105b6315c6278c6f18ca2be463142db850631146218293050f0974615428384ba0b5c618425d85b6135c26e8283050e132c12e44dd85022ff226bc4b11819132e55a84cb179a16945e544cb95622f340338bca898b35f40038d7e898736dc0028db889832ad46e282fd1b8d12fe74389631d1112f677c8a171ded12de791845d1e4112d67a1824b1e890b7e7a580091e990b7616b8c3505be12c41458c1085af0b7425a828105ad12d62588c0e845f08bc55944b1980e17dc60444af98c6319435486a303f512ae10381f88943163438a449f8daa1cca24ec94d128e2b1a24cc65d0ca5125e305860d03ed12561c881f689232ac43988163023207ea23ec99916c6266a0f2c1e51589058e558802902c61cc223dcabb149a2db452a4237846e2aca23ac4f5157511ce3f4867a88d32ad41af81f900b20e72233c97712f207da231c70f155d117e02f832e88bb29942838aba88b719fc09284598d1607ea22ac1e703d20782206ca6112de295a13acac504ea08e411943e787ca0f9c32a43f595d208421f7caaf02f62abc09f81c303450f1611d813f04250ed6284823f041d0ebe0ac822e875b07a404643a7883a106c0f043a58906121c56243a3956a258c19c4333910a223c0fd427b91b22d8c46d41258cfe049433d41bf847608d2040c22f046602040b9c23d03f1048e35286a7158d01064e889cd1396273c0fd869f0d422b1a01eced713a63b6201dc1fb0ba20ddc46d4035940a211c4f8402b841a2b9410840298e5a2ac2013c5d50c9d0096014802503fa00ec0208035007a2abc013802b075e2abc55d854514161f4430782eb0f761ef43f781b9144627cc4238189075a253a08fc84503ed00ae01e8aaf005600de3e881228057047c01e8037005600940b98aaf14162ac455a8333097625fc4fb41739562047c01b802b004a10d208fc03d155e282c08f41618e6a2cf4399414d8fa21eea08fc03d155e1f44091811e826b247c48c81fa8247183c3f487bc823f00f455780350082000c014802503fa2ad408f87d1155e05841fa83a5078a2acc2fa8a810f2a1e5c3f7876f076a06fc1d3411f955e1f4455a8aaf078a2acc3f3813482371b144cf403f95fe06ea013c03d155e00fc01d80370082000c0158025004e07f408f8a0b0fa2046c1ce840b07462abc3e883ef0bba282c1d081fb029a048c1d1880f108e21d2091c1f70ba9046e0158025023e00dc1ce8ab1004e00ac014803b008200fc01e8aaf004a047c1f78a0b074600dc01a800303fa2ad419b8333097620a408d8aaf0fa209ea08dc40d1566046c5ab86dd08aa0e8c0ca81731302271c0d481fb024623f222ac1f70ba9046e55987e7074606545598455023a046c544879288ab0e8c55985f5151223f43c989bd02e6115222bc983130207da22ac15f03ed114e4238874889b0ccc55a442f99d63402204cd35048234da0c5c82502e3240c5a288fc823f00f4557803f0076010400181fd14161f442058963155e282c4a783ef032a1f441d081710d7e07dc2f8811f031624020b8c19502e6211c43a880f02e207ec0918900829b1b6c0a68a21085d062608e814503ed05ce0b9818910e90e9e412844c837f2ac40df8b0103710e962048aae826b2acc2fa8963026a2acc5408aaf115a0e941da83a70f2504d65598a81072a23fc47c81fb026a1e641da882488a31afc35b444f8db626f2167c4ad059d113653e838b138110e6091812d0d01109678582451e1909ee5588aaf0c1e107c096843915fe09ec0dd84ad09760bac3e1811d028a07dc4c0842488732ac40df81b902ba056c25d840d03f625b421743c59562183c1e2827b0f790f1655881b9078a12ec21c444b83f6205c46e444992be0e32223c3cd16460f22222ce1f1c69110e74a822d1d2d10a6796842888832c9427b443f8f3a2aca21cca0b12fe27da21acab5095a0cca218c8a711620f220c5c18b0b9e07ea217c18b0352270a123c2471e6d10a61238f34884f27344e58ac6884b211c4fa4423909221d2210c4f9162213ba20cc4190d0106a60d481af10e5107e3e8860f0ca1062e0c5818d10e5106659e8682881b2abc3e8840b955e1c3c0b3870c87eb0fd45574195825e0652204c16d02d21c2a0cac19503f505860b08aae880f182c2e643f582de05ac38543f38d8a07ea1f8cab5095a0cd21f7c94f07610fb628281eb09e906560ca81ad10e50f663ad86b6878f141427a43b995120ee20cac12f03290f1655884ad03710f0e39e8741158d091e79882471e6505860b081630e150efe3b9877103ed0ee636f8792874b22bc1d243b78cf62d2433e43b58ede1db40fb43b18fa2183c32743af8fa21fa430787bc875b2abc50589f3108e27dc55787d105d6193c0a6861503ed0ea636c81f6874f04e438643a5915a07da0dfc1bf15610b1e16388288747255c4a183cc826704cc0fd43a18e1a2aba0cac19503f50e7e3f487bc873b2ad419b8b1b06650cde19b8ab487370ff455a42eb955e1f44175439989e62aea175caaf0b26282c38642e585d60b940f043979562056c25381b4872b23e40c788fe8727) (ReplayFast.packedGroup 6 0x314c14884bd18d50c6e12e831b096a3152212c425096d174e21285d28b9b17342e946699daa3b9a333ced31dcd196e76a8ee48c8b3b4c77246419d623b0a31eceb11d8118ee739835a8c6b392c730462d9c923982315ce4b1cbd18a67248e5e8c4b387c71b46139c4238d2305cdf71c1918266fc8e0c8c0f37e470746058656378a14ccd5b0531180e6ae82988c0334cc6a345ff9a62351a2fecd331a9117ee6848d1a8017002c67c45f9801633da2f3cc53063509762f3825d1859179e6148c4085bf3cec16f43319e720b7a191cf3b1e7d0c6679c8f3e81ab035467042d381aa337a005c0d50016338a141c2d3198d03562f3831906620c8c06a82831921179e1698cca8bb30b4c66442df9e7a0b7a123cf2f048d12de78f84b68ba73c7425b452f9e3614ba2e7cf190a5d109677a84248b9b3bcc21244cb9de2132a25fceef099512c677684b086b73a141ad43599d060d62221ce81088612fc747444388863a722e5ce150b9337fc286cde909870a8c6ea432b9b4e0caa194cda506510c866d183208983367c18f42a3869e13042618d9d054636b2261c4c31b7513062608dc8853335b414c42ef9ad60bba16ccd6905b113166b282d4869f171c1a784c51ac614346b944c5898a36022e3cd4d0b8b34e42e1cd230b8334342dfccff0b7b33a42ddccd5064b0b8c660431b98d20a42171c4bd0b760c9418d8c8918ce0b8a2ddccb1196512f662884b5985230f2140cbbd05010d765dd828085bf0d7416f84b51e910b7e16f8f5086bb0d7425e84b51e8d12f616f8f4e884b109478484bd1dfd10962128f128997132c78384bd1df9132e2128f10896312c478284bd1df512c62128f0e86b70d6c25f8e9286b7110c750435986b212fc748435988863a7a1abc357097e3a321abc4431d350cae1958357054636d21abc4c31b850cae2608dd086530ca419582a31b650cae2618dc0865313046e7432186420ca41518db08653130c6df43218982373218fc31f06420a8c6d74321898636f218fc4c11b950a6614c831f0a1a35ea18fc4c51b110bbe1ad82ef0a1a35e2177c4c51b0d0b661ac82d90a1a35da16cc4c51b090b561ab82d50a1a35d216ac4c51b050b4e169832b01aa323419042d3996232da148c29106520c7c1778c8a852332c465a428185b212c414082d505220b4c265439b9092213c1cd83c88103020455943ad83fe02ac1d64137840a06040aa81368a3b0f8428e45b983fe17442e645b783fe17642e6449f95621cec24f424b84962a72046c1ff012602322dac7e909c91286557873f0941033e0ff80cf015602322d9caaf140e1b2c38943f5847604fc1fa83c488a30814228440d83fe0eb20dfc40d1575048e559814f037d01064e589cd02460102004c0091549009e30a8026880f07fc20342b7856e2aba152c00505490e161c28aba89ef31943488c62834319445a08656833f2abc0cf8afb034113ce55d84f7164e13ca066c207019916c63988ab08b5f13dc55d44ef89de2aea27cc4f9157516b63cd8ab28b571e5c55945a98f322aca2d3c7951565001e00387fa8b331ccc558457f8e6a2ac22bec715155d15ee000880c848b091451c4579800a210a2a5c24b0a9515de10386088537000414d4575800616fa2b9c22d12d515c610281368adf087c380456d83fe02322b5c1fd007106ee0dd8ab082eb087c0ba44c7848a131a0dbc1b7156106960d28aae8337066c557456983422aba0d1c1a3155d159e10286b6846308c4559423384662aca146c007051908d611a8ab28acb1c4455745638e262aba2b0c70d155d157e1258a9c86730ce455a432f865e2ad22aeca551575156e0048aa48ab3293455d454f94ae2aea296ca53157513c65278aba862713c455d42db83fe1732143c0090a9d094e50a845d132901460288599155d035618980d518da318c3488c6481ab14b416d8c4f04a60b6c627852d01aa0a1c6208c2905b212c414082d50522132c1698bbb15b62ef2129cc3b187e094c14340d5984a035461341359c9a04d4727419d833a2aba2abc2f705fe07822aac0dd01b607822a9c3eb12760f322a8cab1030205540da441f8b26107a2a6cce50e86339a162cab10e760b1229bcab106ea058c39f81fa8a6b24844928ac68a672884298c9f716ce27ba265c4cb179d0b6e16d8c56896f12dc793452f896e3c92296c2db18b10a061408bfa896312c4605452b943227da28fc81d12a2235228ec3eb103a237228bcf0114463c0a1a2cdfb068a37f228acd350f4234da288ce4d121e393a287c74903c607ec00281f88a1b35c43f78d6e8a13350c6a28d351a6e34a458a8d208a0f1e4c559450187922bbc1e944f58fd21ee2272c6230f7106f60de8ab089c705640ab8ab30fca2ac226fc3cf163a0f22234cab505ce0ff423444dd9216241c56344d7912a22641c0c38115750f5e1eb83f907a51086256817b08fd0ffe426858b10e90cd61fe83ff05c317d433d42dd88422aea16bcab10dbe00a2149cab114420e42147c14100550a2e557814104c60672138c107022e21ca137c5a504db0cd455a425b83fa15fa0a0c1410d962aba12bc89f113607da07fcdfb06aa37f2005c25b09ae095c1368283192609c416e82d7001609bc145828f18e6318c63a8c25052603fc6138c650c522fe207fcbff182603fc6138c650cb6302207fcc21181e))) (q (ReplayFast.packedGroup 6 0xd743bd8281063d173628b85cc884b145c21245d38a2e174a265c517099512fe28b84be8c83165c320463d8b2e18f21acc83706b10d6e41b8e7506b523a62cb8eac8a43165c75744a392aa157a200c5210946100413e8543050d05660ac85708c1b183412d48e38c1a1bb2470c4091a8523664fe8a03158d22ce064859f08b5128655784a10b1a1cfc45948cf8fd21f12466c8d716be2362465caaf0afa22ce5a78462915734d412c8d3685db0bb417981e0914317b447e469198ca1a44631489b82821b24109488f92de1a9c4cd48819dc200f243bc81b03f520b676b882d1db121c6140835d05ca10bc192854d19a521ae19f8341158921861af82bf0671028604f80a111a9160e2cd858304b5217e04c823d0425213e6f38ab51c12382c421c3451bde21066e98dda907f381470383451ba6152241ec2470b9e10a441a425d8fce1d9c12e41b3836607644e2483b895a12ec4248833940a27e22fcc3a31051002e1ae85f91076334441c8833001520ee169800a90731f6c65e45979d462614752435d990a050464342818502165c1ae48379cf2255c73b48359e820b7a419c28301a920c6252847e905f168436540558a9a32fa012c055004a15aa416c9e113be07ea310c6210b42096a400c801138920ae0d6818d11f51d363a68ab0904f017c021c0430ad5208608181130cf9039607280e30cf5203e34081010cf51cbe0c8872e8d5b07ec3568819035e21f238cc68b0b1e1c64406cb3f0ca1202e346868f158d20265a088dc8bd31a242f4868080a70094029856a900f129c23f44078bde101a1d0caaf142a1b241d0424b9412092a0c9c877032621d2402c2c10535200e023856a876f17d41db472d8e5a2ac2400c19113791ffe34a8693158d1ff653e87d88ff717d43cf47f9869607e2361c51b09f50ade557873b0d860adc59d857c811f029c04747f78e7607ea3facecb1db9075e67281d719cd0a462a68cd3069d09762f7850684a3097412882908fe7376c6f7474f99ca1d3c67347e39dae278476c47db99ca072c67347d986ee05c41c688230fab17ac0fd47af95621b544e2816f0afd1e8e48685eb11fd1e8675c8eca8eeb1dd4558476f95620b5c36f876e8f3b33943a48ce68f3725844ad8ac68f33342c689479795622acc369857f02da10fa2d6cab115661b4c2d6816d0afd1e264c587888f2b34d43d68d3682cb16a40b285068f27282c4f8479191ba04bc46a478f903a28143924789902215ea3c0c4dd12051dfe17d82f503c11df672d85108ef7366440f8d9a8ef320744cf47758dbe288416b876f820615fa3b6c6c713a2264a3b1c56703ed1d867228e5a811f023c2b644918192031408284908eb3018434f42c385860a6a3a9c3e107951d462b0810b0ac51d3651082d68e973af43a2cecf1dc11cf61fe85008e73173425f82470b9e0c6421483308e6f041408b867c8e6b0f3c58f83ca8e67344c694473190ee2d7c43c472f83622402099c5f511fe0e5409986808e53177c46f47278b1607da392c99502d626722c2c58504b51c7e3428b450cfd1c76502871b903a043e43a810f10f9112e1b483770bbe112a38cc58f0d16195238ac37703f6205c46d4713940a25b437d47118d1217ac340470f8a0a0c4a386c81d14e62352385c593142a21d2384c5f105b51c062cf85b1022619fa37fcab30dbe17d454485068dfb045c08786508df71a9c35646f994e6147a37bc7cb0f851bd606b80d903c108ce1188aff04651bce06b80d90cd504ae12d81f6825304ac0948ac48de3298455d845d03d611d2377c1f103de0c02376c58904b51bae0be81e08dd30104353858d03411b9e5638427141e2662372c7e10fda109a371c1250cfe045c35346e18e121c1423e46cb8b16096a35ec13d0d73055c2b846b7827a1ad60bb85708d67049c09886808b8b20742e246b18bba1a2432946af8c4624fc2ee86890fa2194a356c99d1336206436381fa8d5725c44b981f68d5310fc5ab85a888ab078422a81368d4f273c4e881fa8bcb17942dc403f956200fc0dc46a5940e27ea022c2f101b2011213cc27304f22b12351c7e10f8e1ef2350c2a105351a7e02180d902f215aa34dcabb0a0a07c423a43ed87da2aea34cc7e7156519d6277867383ea07cc0f0466f8fde1ee2335c417082a07822f3c1c3038e07e22e5cabb14c225d42784045808a060c2b545c98c3a0b6a180c301060607822e3c97b12fa07da2e2c93b11a912c676d84b08b873ad476443579d5239f41ab45c19ca6399a18fc31f1c8516fe7148e428b7b38a471e45bb9c02385a151c2a31bd515266eb8dea898b375c6f844c1898a13022a3cd3b1a9d14a669d8d548a4f343c692450f9a1e34aa192c3251a010b8e1718cdc8a1b330c66e44c385c6335a1a7ccc319ad0c7e18f85cb1c550c7e16a85c91c310b5616a850d1c050b5615184c31bd90a8e15182d5063e0d3c6d042a38546376216ac4bd05aa171c6b344bd896e17146a844b7880a170c69e4405880a17046934405880a16fc6884405864a16f468142759622140c55984ff04e90c9617285bb19d90b96171832519b10b8e18d82e3198900e6007800d03fa017c172803887b31d1c0ed850e850b25cc10286db0d820f620a4c28502910b3620282cc856714a415944b58a92149a165c54905950abe2a382ae84bb09742f3429184ba) (q (ReplayFast.packedGroup 6 0xf4770405d81ba01742b548c590161f5c3de474b929e164c32746139bb637d446186071c3a184c71886291c8a165c72d864513ba1d2c2ec48c39bea213a3cccd430a1214543cc412f825e2314461810e953f1684376479795422dc454f45ad95661e5c5a385ac910333943aa8ce68ac71d4444085629547140c2a54aa1918e23144c94a9f918e23144ca49bf937a2dc44df479f8fe21b7c3cf4a9d9bf637f407f87f8953729840d64a998afa2a5e59d8562952b032406f871495271f1c3e98ac6952300140fd4a8f86ee28bc2f6838c950f17c433d436986d217745174a83924e0da2511c5a1144528c64848a3094ff1a9c41189c694f32ad41af83f0847f08fc11c8ac494eb23044dd4a71802e00441bd48378312193a0a9cab30476054c41b4a6f956a0ce4570826c94d73ae43fa4a679bf60ccc6fe4a658dba159a447c88f166e1ac2320cd6104ce357a06ac64101aa297c66d40d581aa33ca52fcce519ce334c5868cd0897712ec55a46ed8c2e1bb252cc5c70ec529562a2875386ca1d4a529c6c9103a1a764c98b7113291a5e34b869d03f5104e0f3841302b1294604f826304162c3c1044a4f955e014413181a4806700cc0d24a4d8bea203a15ec2bd05351a6e55787cb0d35292e424896d1493288450289fa81a305fc0684a47932e2d844cd4a438c3a187c0fb4a3f956a01941fe832e947b07240e28ac4947725d41df8a58819b175416d407391f22da447d406f83f205cc04e806b80de01cc03580cc947339147678e5b13ba24aa51bccbf0a1a2abc6778cf10fb633441a74a2785ce289a3c6c7e70c1e1a0239dcaaf0e761b142b1478b8f1a1e2a51ac95f12c60f32514c6df144226f23c5c6d70f1628a2519c295036928c640d8516945f0ddc0fd88231205168e2d1832e945b160c3534a2b8b461132514c4590d09289e1ee83d294472ac43f882d6911f1774344865490ef2984353888f12361b1443b4a1d9dba132a300c7e70f7117f630085fd1a6a34dc6968d21162a347a44ec93b113a24e2446c651025a193a0eec99503ba26623bdc45d14c224d2372cdfb111a37f231ec117020a1a0a290c6e50dc50d6e1ad852086430d6c31e42d985b20c82169c2d319e5190606a8cf48a431484320432b8a423afa194c3290ef60cac6f249b5865237823eec3291bbd0d6673883588977288425d8ab08a472a3c2918ab284cf099c3ee8aae92cf031c4da48b38182259a413c0c71165034606888268f13211c3c44a0f8c1e1f84346867e8d7b1d742eb85c8882305dc35e42f785ee1042471c84d11c51ae620986b884bb097455942ab903e0aaa154c81f154e0aa2153c81f154e0a9a286c4c10a1927f6429885103ed27be53e854e93db2074502887493d30be455a49e195760e9c18949df94c22aea208c41110092776737835893b32ac451081629377225c2f8838c936b1a9c363899691c71684471460d8b4218324d8c9cf10462702400c80103f5259e05e8893104a259a4c8ca710abd263e411877503f526362c0825a91d30ff41ea470b8b2a15822d2c81d0e15165e2cb863c864b0b94192842f0fb63342033c0670b4a2ac2035c06b00da083a221ce57046723a4735844280ef26243dc407584662aca039c07300ee083a037c06f00ea083a4c5c653166e19523fbc73f0fed26263b3876503ed22060b781fa906b3acc75c8ed10cd2173412388350852173c44084be930f2b1c4bdca6d0abd25ae3de8b5b0f7525a66fd83531bf9259e23388150af5170608181fa86a70d4c55a43578b820d5a42dc85b1bf9047e425811e92cb24fc49c495d955e069456e81a292b31ee45a587c085fb0bf455a4071841601c4108494b9566347c28a89459a5234fa3a5c5210e9505ce11d817292830d9428284fa926f1b144ca46d395621cec369857e926b2aec28d81eb09e524c6559880f02ca04ca1dcc3b9156522a645288a903ed14266a285091a3e34a20dfca7d037d24be150831c834f04f40d3492b8a423af20cecaaf02fa067207cc0f901ea082a494c5e30419249e2ee81fa8d73060435c49258282264a491c76915022962283c7e70a0d24860328434923f271c5aa89c0923729844b7891292331f4409e8aae833b2abc244819c922f1d7c5338a589227265c5a7899c92231da453f8a58833b013c0ce490f827608ec0154905904a15ea41bcab3046a2bac1184809827a098c105426b84d6082a0f1c277036906b64b78a7d14b1043e43e810f035a07ea0edcce519ce076c0f181f888b31a2422c408584160214107469b955e1b24503856080cf019c55a436195760d8420e869b074d0d8655d85050b5e13e40f783608d370d8434d436386c61d4a39cc7ef0fca08d21cfc623073d18ee4a58955158d145e40488d686bb145c768866911021ce2141c35d19a62ac45578cbf0fb60a0c66d8cee8bb3145c39c4597906e18ea1abc597106e0d5a258c5170961110e41b844289830d742ec44b78ef61302190c77b06410a061ae8281096e3552194c77b065118163bd860485a70d7416948f786ba0a0a171c28106ba0b8a06ac35d01a90a8e140835d0ef60a8a202c35d0502101216ac28106ba1dec16a8e1689870a041ae84c2897b0d7414084bc91eb0a041ae84b71a9d0c961ae828106490b961ae828105c90c6e1ae8281063509461ae828104a117ee00585fa863f) (ReplayFast.packedGroup 6 0x5460a88391055a17042bf4491940a253c13d837709222b54080858f10fe21cc1f38849109a211c5718820904f12ec5588373052725b44a7881d11e2235408e829280832ce40208acf156a11ac23681ed09de2ac455d846108de11c425d883112da209a567cab5097611c4236846b08de1184418896d16722ac40f6831308ba010438787e915ca0ff452583c8904f22441bf8b2111260f2456783fd104d2b9659f8ae512ae0f2a59cc4ad15691c362f0870c966b253c40e887495e317c40394a9b912a2a6a524c42f00aa0c9241fcde7156a37746f7883e8083292455880410c3613d2575c9610ab52b9649f8891167d29262568ab4943b3b847658a1d1079101e2ea840690432ac42cf8359104126c640e88d4931b206c57848f196421ec65188a828e9316744c644138b3e07ea020c413156201043b98771159a1d1e4ba8a48882712b455a41218e8e1d240fd40e9827a104a020c4bb08e211ac30d81ed157611b4090845d0b5e29cc189836f11e225b41bf8aeb15622c841b2837314da2d8c07480d30aaa081409e857102ba26c456089bd104a010408e85dd03ee07ec2ce8acd1319010625d87b1156207b43b38ab30436084413382590082253c3f58ad500751ec60fb894f04f61ec41bb40e9897611ac30d81ed157611b4090845d0b5e0c4c478896d06fe2bac5588b2106e62b9422c87e901d2177459c81fa81d311c4230861b03da048422e8a7316c611b42358abb06260dcc1b285af06fe23c45758ab1097625b45908ae501d21fa422c85f10d0a167c4a7803a81d3379c7628e391e2e352c4a7803d1c463acc13d890d01d20dda576c6770fb12bae2568ab491e3129455a412183da11ac2368abb15d60dcc3878b41156211bc30d8b3512da13bc09084bb1122224c5b4837f16422b3c4138af312ae23c42ee829303f523c640e88d28f632b542c087b10c9d209e09087e908b2209c0fd85eb0e221a1447685a115da26f2413c8270b3e23c43424b41895a2ad259ac4a515692cce69a82551a6d2bae6a58b331562379c57585e103da11ac236811d0bba2cd401e896d1d8a1c3c7118b411e2e3acc2308471097638e45188b2101d22a0a59fca3116422a0c59dc4591673209c2cf8359968a1a12149ca05103a057c56688b3131a16740fb40e99a1617ec6688ab10f3a0b4c5948d170bfa0a64288861b0fd22c542cf876f09220a4c29b8ab31a4237f465f819f081234b447b80e91a86336c61d8d5719de0c6c1778b25069e0ca4573842f0c16354c293844505b2151c31489b5096e37cc6ee8e091bde2c4c7028e31165e39147168e5b1c820c8472b864506b224ac7678ee1107a132c76e8ecb1d7208cc7318b3793fa257c49c4b35894a2ad2599c4ad156926364c681f6966304f42b84aeb83da11ac236894f103a1c3c46a4ad58202195407e810b0b61040608081130b611c3e55d83650e1d270e10381fa8f132254412878892430404326418f831e270a47ace5715d523862fa8a8900e5173e2e784288caf099c3dd46138cae24843094669924219a2192c8e115aa0c9241ac92110690d76490835c90e3238456a88708bb324842ec45bb8cae16ea140cad511c20a02312c6570c49111632b844485c72b5417142a395aa2384151440595aa238420244c395aa130a25ecad511c212f2320cad511c223d2172cad505c9094656a8250885f238421745fb91c217ea005c8e10016342468e431f8cae238456a8641063d091e4908246885324842144b2f8cae386a594c8e11a0d2c964708d049627195c70e470d929e1c3227ccabb09f22c4c1894b2395621fa42d0802895e70f2c57983d296431b544e88ac0963f00e41bd4b1d951228a201cc04701ba00e202ec04700b92c6e2aa83c885ab238432b8ad51bce0b5241ec9210ba620f258cc4091a3d2c5e0f586990f71057e0a2815f13292c56558859f0e922a82587cd411a16149a586ca0713e12c262cd85848a5314a416c4b0382821ae2580c66b09f52bfe502897513e12bf622e881d133924867948a8b1e55195e70888991c25142669785088ca7248455a42598ca62ce432b411784e2045c5b3887a84ab096412a81f891c333ec0f68cfc8ed72acc6908d2d11c107b63b581ed15652be66fd88851bf92bde1f283d095eb24ac7674af1939e2672375c17f0dd52bbe2a384b695db05440fb4aeb899608cc5354ae9939e244a0c6c18d035e247a573cd0b0812344c4a241b1831e06c448f485f84c6217a572c823123e06c40b84ae387fa034c1e643d187fa034c1e8457b83ee22a42bd4ae186e60f2256fcab5095a0be41974add9286255c1e94adb95aa313c34882e495af05cc11b431b86362b56612861b184d2b4e3ee8df295a3253c2f088d2959f208c48f80df01921a9a1e7c3e101a60f3a566c847109a07da565c5e304152b26502899c95871d6c3ae81f6849f0d7c127886a91af234c5b588d686371a4418d49f5944225b44fa4ac193862d944e248219562167c149837503ee17c44104abf8282265255ec18103060dea55cc3f907b60f3255bc17f02fa0dea556c6c508f91bfe55987f10dfd2aae55d840f12692aa616c8d3f1aa52a9e36f89c885b3190416c44b78c8212da177c64105dd180e32086028533190414c42a38c820a8a16ac64105a92a9652d880a95431fa42d846699d8a0cac76786690bb2)))) (q (q (ReplayFast.packedGroup 6 0x2ff6590895f15820b6438886a697f7257c5e74b9787d203d45cb4acb88ba2b2a595c70f16560f1a5fccb2b06252fde17388e897eb09441a74bf39c122c925f8c36507ba2bca5f7c37b07010f1e1b283c697db141404f820e8d9f25e43b286bb0d9e159a59fcdd316852be66688ab1197e2abc5ca8b4315f22df459f494b9a16344c287894a9693391c72d41df99ca077c6734b43898a2cbc6f38548967f2dac2028aee896f342c2028aef163212da49ac505126924065a188da8c2b2434480424f849e0934435408181520202066c61501992c5e1af839c87b30f646724b1399ca048467348359c5a20d2402c36f1009180e30d81ed162d0ca6301832885330a6419446058c061812191c2990c09091e12383228633091c18c462596261892594cb131c652c965898e3085a70b4c59440d581aa2ca2177cd5905dd2bf66788b24918b2d2446249e99276258c4a889e907a505660f3815895432cfc55d4a95942e2bf24b3c0e1152912365508ab087c7032c4b34117891a0f8a083c107022d1b763b289730dba11420a1c14102851be61f086f897d7115c5e14be98fca1d321e7c365079d17ce55987670be61f941dc46139aae354c177861297cf14145284be58dba141a067c093019d15de544857697c70bf41e64be182822f4a5efc45d0a3d2f764a7865904f6163c1bb4bdb86ca0f8439a4507956617d428347fb910e15ca368ca890dba1fea09ccac1027211f2179c2f303f61a9c156813915810bce4e886d115810a6e15d829a80bb0bcc02e43ad812e0eb24bdc7e7101d029606d8091814a0242334c95312f5190678b866882ef05e40bb81e0896f190425b48359cb6390441a4af785ce0f9457b8bd9964e2b8a5ebcdf31c1101760bc805c9547198c3f6865d09ba0e32186c5971cb62a8a185c30b06192f5669f85288cd3391c72d89dd06b619a457dc2331cae24a671c8e408c9f2f2c1338afb1252193a2b4c3770d4e15a40fd4b3b877e2a6a16cc0c916750b461b282d085030a0416c4bd3940a20744ca4bd190f62d9c4394bcf8bea2a242f48681101e1a9c56089c70dae2f36411845897970fd4282806e96a7257c5a945778f5e263a22dc5eb0aed0d6622c835908b52f263148e450b2e396c4ee8bc79d8a3acc01e85d8978b0b0c0394bc3959a20440fb4bc1921a236a5dfc42f0a1d2b3e0658ace944f0d945134bbd8b4200a259bc93f0c222cda459c85111652b665448825130228a22b4c823103615e20d1c1a315b215a2141c283164928de51b8b24965f381c597431d87ca0c72401cab119a61f6c16a42ed85da200a24bc459092e19525ddc8c91c451806521860088e329cc2384bb988ae14c25dbc21f1539151e2a384b693eb28144fa4bb5834a05044ca44e58fce13925d9c32b1d9d151e5c4854697630b9c55a4baf9562334c3ed8404975b32fc5578ab119a61f6c5c84bab9bde2e525d4c7e70c361ee24a5c94b081234fa5d3c84d13112e9602481a49747355c1774ba19dae274c76c47578eae1f343df43e38a760f8c4004b9f93121f9c4ac4b9d8cd624d25cdc7e5131225625ccccef16492e5e11f820e82b304f40ac483593ba395c495823310690f661ec8ce6972b38145974b93856a1a9a5c8c34f085d2e3e0f781f103c109ce139828c8c271f7416c8612880f1d9c2034b8d8ed22562106c20d15f6083a5c5c42f1a292e2621785268a5f37ec6fe86e511122b1a214c52f08512e1e6ee8dee970b149c5774b838466376c72b8def170339045bfce05165e38b25becdfb069637f241fc83f165d26c653089b096f720745644b738ede1d125b6c48d15892dae6728ce703b6081c090494b9a2a252a5b0c1ed03d62acc587c7e512b1252e68f894b1a522c3a5afce4108852d766a982d8812302442b64aa393ba19144958ecf1dc212fc41e483392da20ca400c265154512f625e84b68e8b1ebc40045d98c8a24ac3a285d896af3b5c4e98ed88d8f207450286c696ab17ac1c643f784d20fdc5514b539276212449c45d786f60f22097c3e5140a29cc37c851d0bae2b340974b4f83ee1af62f886bc968f290c56688108b771fa427a8b590f790a8e15182d50b762d061a28dd2922f25fc53e8916967f144c27f85ae8d8f1b1c4cf4b398a9216ea408c8111209263e5448ab1131e28a2572c12503f52b3e06283770bd61122524c90d11991936089864c80832ad40208aaf095a00dc55848f18b1a1a2c0d048a18db2159a43fcaaf140e1cea413c96312be140229bc2c5156207ec2cf85369043208c0b8474988b206823a3c81d11a5170648688a0819b1d9c066449192da1a92237c1fb0d4e059c23e446d86fe271a0a8ccd102a22ac2230c59f0051010655a849108de11ac230846d08422ac402087468923010454d87710ee62b32020c60f008111c638e8712819b17cc066430d861a067a11bc23f046d0a4e13387c2808311b4235846f08c22ad42108ab100821fa43dc415189862922020c60f008104761bb85dd04f5010655a829316722ac43f48abb00820dfc25d847108da11ac237846110622ce4558896d16420dcc0f6870f104e2d8c4a78a05092204742ee85c111661d240a28150852711c4236846b08de11844188abb00820dcc0f6870f16722ac425d84f308ba0a4a3a4c1f70e9216240fd818d10fd170608e8a0512da21344238acd0312) (q (ReplayFast.packedGroup 6 0x241c26e8a930abd0c5e5068913139a127450a88dd120e1374549855e80d70264035430985f228545e98937028204dc22a86f500c215ac2a984350b2a1e44602428d85f225b455e8373142a12b418481fd01b2018434f856b1786165435f8565055a1fdc146846e861325b41b9836f06e228541bd8455040a05045f58acd1332187c516428d8eaa00fa13cc96d011228545098545156607ac19887fd09f2140c17c850107f20ff44b182dd0a320dfc550881f095a26545748913126e1afc05e889306da290c2c58237040e17ac09280730cf61a0407586970e62093c414826c849f02c41a9835502e62b1413c81f904be0a3211bc22d0d4d02f63ec822d018202f45e1422d9486203c2f881f7159a160a044ca1305f201140e680890fda1f843f784ad0a8a281c1fb8ab303d61ff440f824f06e20dbc1b98abd06f6115423f8155028225b424081dd0dce2654116895b120e11741c684f30bee146411b424f94262bdc62782510982035417c8545008a07342428cbd052234643b58d211566102400585ff1a962e8c19480890fd2334c1a78b4d0ffa07ac1c48e23095a281c1a28eb30a2238e47318f17103e0b74280838506620dfc4b1896d132a244c49b86c90d7e342c5738b5d136a182422286290b2e093c762803d0c8a2acc2048d211d66144471c8881085e149c5778ddd11862c947228e5b13ba24ac7678ee10ba60c642e784cb1dba3b2c75c82331cae39044028e2c849f1a9c3ec85eb06da01cc184884d188a019c36541cd8a8a026c073c41d185d02262a282f9095a022455e831708fd02262568a1305f215145038af7090a2acc3fe81eb07122a8402283e507ee207c16e85010e6a0cc41bf851912c6186c06b896d1226274c2cd899516d2224c44b81410d7e07dc22a8089053a073455980eb01ce049433f86a70226000c231817304ce226c2f1886511a507362c186a7040e17ac33d8073188a29e4435824f029e07322cdc7a30c362acc40f811b132a000c40781410d7e17c422a8001053a07dc0b9858301ce166c33f811308c6099c44d8865014107360e68174942722443c3493d8d4e2ab4099421f90e604642b240a785f215141f283d503e2024c2b685f711221124483890b159e2fdc4b181ff0c4612b455980a7043e1f843f686e7127a284c49c421f8cf6203c35383771226087c378835f06fe314a509c6bf13f924f649e88c118991b9e3738a130dce29b44ca4c53988a01ca628c99503122352626c427122528ae51586ca8d0f28543538b930b221a1c08288729237242450a881f12262a544cc88c9051e1b1401d823b047a000c407891b03f12e4e4e589cd1725312e0428143041531261318199041519ee03380650cf5311e5398c02988b20a4136438987120de41894c439566146c0ad822e98831b144c9469983da07ac34c87b8987f02b405883a2928b344c4a28b5c890b122421043f7890a0fda148c50d17320a4457e4c378d7e2652146c1cd05192de6133856285c31f9c170491b815a02c453747fd96f21ff440f891b0d5f18643e886af11e21a9a3fecb790fa2151417c881f186e13a4307891b13a223c4353888f12ae0f4c4b188950ff92c6e1fe8b1a986f151417c84ad186e0d941b98abd187e11fa61bcb7905f2151430787d1103e23c45308a0712ea24dc61b43338666194a61fca1716f21f4440f860f11e229844ba8c3d8a2e24dc1bb4c3983020782505c59314162b3443a4c37903e22541bb851707060f4c53e89630fb130d622a8ab2808b01840224c3195be194c04480b318620aa25bccb79112a1e1a18ac81f07060c540874b79912a2de45598a61186725d44914b7996f213a4505836f06e2207c5308975132a050422a81fd0f122cea5bcc2f90a8a140444a896314fa1e8c40f8a6112de2a6c50a87730ee2046c248896f112a27ac5bc4c31891e0acc2494c2f8dea0df2248cacd0921046e51786a702352de63c48bc31486160a296c52d16f213c23e0c7bb169a1f02616c7cd0c321eea615cd3f05dd2ee64268bb898531ea4548825497cb2acc5448be482d327440b4847c984f2acc544884d159a26245f24c258b1e1a2c32847578c1e1d5a354c6a915652b465b48ad0984738243124c2195de145425b4a2394462ac260fca170912307640e887487b31e5445583d897572a741038a66906b3acc5928e450c5a165c41a42df85be2a0a402cab51bce0d145d542f585ea201216fc8170a2d091e12382de8f0f188c5a946f994e61be428e87870f2d25060f58940919b29cc466431d8912013c18e4a4985ae2622466c5df1491043e3c8810f11b90b6648685d11199031e06382d8941b28344e5899c983704f409b4c1981a623a25decab10fd22ef244ec9631139305e4da8df2982b01240cf46938d2607ea609c6f503d607841bd808d043a11d2608c1eb083a0e9c1bd80ce976f2edc5334729921a1ca2607c427158e28344cc42d795621f942d082d6948f05f4598418f8d4e291c35386db031d303653e837f078d302e6a58b5c82d7285c244899d132a05ac08749c58d4e1aac4e24bc18bba2f02604c971102103a60be80e8980f195c1054bc9965218945e4418f8d76063c0fd4c05866621ca5a1cde7156a37745a18def1ba60d145ca4c0383ee1aac360899498032054482433188ba2984189431986320cc25ffc5d511a9) (ReplayFast.packedGroup 6 0x244c4cc86f10d7e1b141bf87d906da22f445b85870761064604185450292261420782f9083a026c58d84ad140e183c3e888f1103e064454485f50fce183c2f4878d00e61a9c41189990d8a11620c8c963030b30fc1e9838312ae0aac35882b10d4e0b2c4cc82c70d8a0e8c0fd88850ad105262a282f90106183c3e888f10ffa207c50382dd030a1ff42a282dd05f2281c041860f0fa223c440f87e7151a04a4198814915e60f4c4b185e90d4e17d44c9878d00e61b145e64185956607ac198837f02920f4c4b1819116e227444e789950fb2116435f818506d9064640f896d122506162c381a0829323c440f89570d621a9c4b68912825307b43df40b393121802058c3ff08cd02b62c88737101e1cc40c28a428113265448986bf0322290c407826c8107020c50982f90a8a1ff440f84ad011201140e68a07015a0d941b78373157a0dec23f81ef12da0c1c09683a3187e0aac15882cb058e10ec35c85af02820c5a056ca0715ee0f9454486dd0bea1f9c40f85010e6a258c30d8073101e0b84134882306da03ac05681ed03d60c52056c96d0662244c4d186a48113020c50982f90a8a2a2436e85f50fce1ff440f84ad142a02c40568a13010602c450a82f90a8a12b41b2836f06e62af4154847f056625b4249812d12c602240f786f506f60f34030869f07d2097c21a4089903e1ff450982f90a8a020c058836f06ca0aa415882cb095a28541b9896d025a258c4ad8c3f12c202242a282f906de0dc44b684ad157a11fc1b98365142a07ac184845d14e629a43bd84f3058e0884197828f0056016c03082ad13321b9c0cc837b0f8e243c11240898566124c15c81490dba1f9c09482f90a8a12b450a837306de25b4096896112b6258c55e847f15121b742fa87e708ba29cc5348089016608a40a0828f0d7215c4163815d065e169c02d82548453186c4b687e70dce1f1c3de40b394e6117450a896d025a258c54486dd0bea0f342a983e907fe2fac30e87670b6e1c2462488c7091e05c405985f8811311741b9836f0dea02241bd4129932a244c49b8a0d139a2a4c114861b0f7902b616e850112c60fec1fe83f900e6208c4128a43101e0b84340867b015a3114134836d0b1603ac3988875116e22e415382b1096a0c9c1a9881f09fe140c09483f1135a1a9c127852487e325b4489432789f20c4c0f68314862f11744ca431582ca16a4136c6b303f5093e103824e84d317d44078a890f4604cc35386c51326117419884f903da24c212fc0b3091d08a650a881f079a154c28f831507fe211c0c48a430f8908962558562825b2a2436e85f50fce01cc1c78829148628fc09640b1942a0be42a28a890dba17d43f3881f130a026c20e86f517b60aa415c81490162140458d873512c60fac039882514860b84096836d0b16050e0758874825b17d44078a890f4624f2058c41d130a285417c854515121b742fa87e709ce13441b98abd06f60224529893704f22b8c1e68963071e2a3c521880e815b02b4058826c811307f454485f514e609e41e68963071a0e3c46381f714862624384408385f22acc0f58269130a026c20e86f50106134455e837b00c2009434f808914e60bac1478173015a02c41f8408985f200940308a15103e294c4ca828f02e602b405883f081070224134809b1426151420e86f517b60aa415c814905f2261455981eb0ffa207c256850116361cd44b183eb01061fbc5a687e10fd21fb4112812d08ba29cc378847904f2078460980930ada00ac10682290d2e050a112c41d0dea261450a81eb0a8a0be437c8481062d020e50982f90a8a09a420e809b16361bd439a83eb07d214041fd896301122f6c15482b902922ae44c28a15156607ac3fe881f095a1b8c2cd845d14e61bc4289847908ca0ffc13c836d03c2304c35f80930ada00ac106820f13320894114814304be274c0418ac503820c9c26346e394260be42a28269083a026c58d86f50e6a0fac280896301122f6c15482b90292261450a8ab303d61ff440f86f90902285440f899515d224dc18a87910d7e07ec2c888730e6e17c45664697810606f2096cb69142a265448988d30d7e178c1b681fd0b16078443a88730ada03ac2fb86830c7a04b435346098b2218f4439459b912628544ca89130d7e0db4521858b10ea21cc07586e289031174378837f0f4611e413c8c1303c20a3c04982ad133208345bc820e84f3018434f856b01e603dc62542698ffa2acc0f585450712022450a881f04d21fbc3f087e90fda09e41b8836f06e62af44b683f708ba29cc5348a6d09e60dfc23189990dce27444e5894712b6241c3ec8aa30ff509e650a81eb0a8a0cc44b68ac917a6283418b89cd0d7e0db424e83fe84d31ff455981eb0a8a0e240448a1505f2207c256827906e20dbc1b98abd055211fc4b682b105660b2c249848112c630fc184845d14e61dec16383a3065e02cc02d806102e60dec60d890f091e07e4134806a8903284c2a282f904f20dc41b7896d095a2af423f83730ffa2acc0f583890112207c240845d14e613cc1bf87a3051a02fc06089bb0c3a17c446088f9105228fc11b891a89030be44b684ad08fe285440f8bd3126e050435f845503fa018434f8bc3137618742f88377101e0ff457183e91861118e2568141051e115410d806103690fde4b68a15159228344e6849d11ba))) (q (q (ReplayFast.packedGroup 6 0x7ac40e896d00e60dfc279845d061100264b680891566207405e837306ca061c1c480ad0d46298453e83f70fda258450f8008815b02f41b98abd01122acc0c3838906e20dbc1b281eb103a09a450a80ad12c625844ad830908ba29a4536877b0b5e0e5c1bf87b90f7a1f1c54981d5084e09e450c884d108e1c0c4e38189048a239442b88da815b12b40448ab3017a061c55e847f06e20dbc1b9881d142a093c0f5826903e602b40448ab3017a061c1b2837303d620741168a8506fe2684279849108ba030416c83f70fc208da116c9cb139a022455980bd030e0dcc40e8a15049e1f643d18591051a030430e85f1045a18f43f687e1093a21ca056c47d12262a541ca85af051e27ac566837f042e2b044e385f10fb2118c39080ac8afb1d9c3dc43898c3a2d1a0f9c81d1556094c54a8141135a26a457881f2830f2af41b98a15103a02fc1c486bf051a1f4c3e3847d03ba24342f589cb0f360e3205ec81d142a093c0448ab303d61404198896315d2265448986bf017a2254449889706da0b74521837f09222b344d185830faa01ca05eca15103a07ac19889950d7e093c05e8a9b14fa1e243b983bf0fb2290c5668582817b07ac50a881d0662265435f824f0e1e0b741bf80bd0fda1f841fb40898dba15f44b687e7142a207404184ad0112207450a824f15121b741b9812d12c616343b38acd1786187c2c186cb0822168c414847a81131404198808912c62654470812d02820b0c2cd813712a21692044c81d142a093c3f385f51512140419889631226238409689ab030e02242d345a58dea0f2a2c6c7e70bea2a245d4855307fe2fac30e85b9082216440838873020a1a122bec1ed0c02224c4238c088ac71b144e8847c84f31b9c53482788aa32e545a18b7d01fe2ccc577454f84ee1542291c51908060a1a283c7e3023a20b2263c695152512ae4b88c0089331cfc2b242af903a0aba249ca930af9123e0ae89be8903253c2d2447b95121702225c829147d046e40e811a88171a9c1c1847d0de21b141bf841086f3102c35f87d10c1e23c41bc847d116e223c353441186ee20840fd440b8fa2183c478836d0b0e068434486a7080e244c45d88b50761101e45e88b707610c9e539832685c30be4022837c8287224c40e8a150fce1b742fa836d148603940a182e087e72acc4c4850687e3183c3e8840b06a50e261b782050dea0e221cbc7ef0fc21fa42318c0e83ab20743e381d5181e154c0a081370de90e560f5881d08ba13cc1bf87a30fb20a3453a871c83ab207443a887d0dc21c140ea81dd158d0e2610286bf06f6018434f870b0ad50e0e353899b131a0fca1bcc98d06f21b144e8899a86f3183c1a981fb0b0e223c1b688b5186d0da6280837d12c62f1437a43538fa21d22193ca1514a50abe15785930341049633f8125172501ae0b9806b03f1088e10d822304210c5e53e847a862b1a0c5a6867c861b183c3e8894f0e96107c46386630cba23fa112c22503c201841cb4083810606fa0e8c1d103f10c1e7708e2d107a390447a42cb84662e0472b42c99bb6230c6fa8b250c0e3914312863506190ae64648170837f2aec44a81be85671b144c9816f0e2d0abe2c9894f14c22854489893710e606bc22c42ab9576298444a89750a9e29f2154c6050c2509e648989cd0dcd090e121886a84d3281c53986c90d39097e2258377120107ce1b98beb03fa0dec0f9813684ab0574283422986da2d3a112c1831871076655982771885073655e837106e6107427384d1074e1be413c419983de10420c8c29110722e620c2c9cb0f8e1ecc3da845113562694481855b09b904a636e80cd03ed044e2c681a10226232a04dc5a70b562d6c559408d83e20232045c2f90e79020e04d837906e6022c041860f0fa223c43fe881f095a0be41b88abd140e09542a284ad01362af4503837105f20de41b9808b044a026c2fa83730106101c3f38545157a281c17c860f0fa223c43fe881f081e201c0948185090a0c1c0e684670322258c4b0839d0ca6019c030868506f61ae40a085b303ba26644ca81d914da202a0c8c5f50cf606640c84225844a26141d3812d00c2258c1144225880e1f9c2568a0705f2183c40f847f12da06140968307074630fc1124255956607ac12a8985081e136c1d3806100ea258c114425583d6281c40f896d187a1174279837f049e1f641bb8b4511fa208c0fd84590bba2f7203ac24f06ee018455982f9071a17dc2f5807503f615a411d823d000a22140fc8025076610d2127c6c513a22662114cc3f15be089616382ab055e0b220e6c1fd0b0e0dec5818560833317a41fe839c83230644489847d08ba1b1427981fb0a460e520c8c72f03f61b142b141858fa2253c50587650f89026e2a2809a829327f449c409b8106026c49f860f0fa223c43fe881f1122257c0a48ab303d61abc0c2898512261bc41bf87d90d8a281c4cc4185903e281c16e838906620dfc62083688293257c448893f0c1e1f4447885f5080e0e3436e8a8906ee0e3c36281f70b0e0ec45038796813706440418ab30292103c17c8545083a026c58d8985095a281c30787d111e2207c0cc88f1103e258c0c2419983321f843f681cd111e24342f5895312920e3421388b712250736353891313321bc4362837f03f615a43ec882b117a22dc24c41998c1e1f4447887110d4e) (ReplayFast.packedGroup 6 0xfc655a82f9095a28fa1f5c53d0a950af638c81fa83730a7c15e40338bce07e401981b8879f213437640918aaa02421e1c8910f0d08460f5823f04210e5e3e68ac30f810e563de8b590f7109a613489f287172c140db438987c20f421bccaaf0fa212821b4cad715650d5604e820c86a728144f8434d99a22ac45578cbd0a9a2e421a3c9831442113a19dc915123a2b1a18bc37f150213ba188c81312090c3614e82bc8577170c258405994de113402c805f03f20aec0f0430992be0e3a183c00915690b861a3823e810b178c04242cd857e050a163c141180d0ace60a81f8815b155c0564049942e0122157c7df0fd61372155c26302e601ac09f802a851b2ac425680650a9d0a0640e8a05084509a65bb89f080af344c3b58d2f0f31013602680570791093e7598bc884970f8460c41f583ea033a024caaf038e01245da424592a20f8408741db8bca07ea0d1c1a3155d009e4a7802683af2abc1e181d715262a5a0ebcaaf0786124a0e8cce519ce076c557854d1562075c0e842378ed21562116c1ed0ebe083210fc7d714ba092a0f9cd0b156634842048b8483ab0c6c2608cdb17320d3c217894b1a1610141408b190a51007600c801b003a11a20e6c96307fa1c420d0c59111950646375848908fd002617c8008830f2aec1c58316830b1514045414786aa1fe2096c36d17d504a622680af065d044e414832e81830dec58d40b192be051a004c009037d01d6503896d0ac5011622286288013151450380c10012261420e80450fa2183c47880b100ea1ef43318593034101d62b18377156607ac3ec838d06fe17ac0fd840b10362af403a837a8163281c1bc40098182011400484850fa2281c3078113156604a409681eb12da1f4405886630b260682058c56306ee1f641c6837f14fa17ac058412d8fa20dcc1bc8b69112a225c5b886ab05ba161c1bf81a107e21974331881b104620ac2bc41298fa2183c3de40c18c1e1f440608b5b0f7503063e8860f0f7902c62d7845d0705029e35f8973132902261f2837b1831020e15f833d067501160048045095a207450a80b10106261420d841d074e1bd41bd818512be04b405340838162285440e8009008a1514041818703fe02e406085f1167602240c88545001212140c3861d0d3207fc058804506620dbc0948ab308aa05041754191832225b44ca8141025230d20c8c01706de0da41bf82dc8253030405c8128830f02242568545016200240228187032207340f980090162073425680450a8a061c0c8836f0a02258c0ea41f3830a08140c0847f03aa2fac566831112c628aa0eaca15103a25b4127899512261afc5f58acd0922160c4d087d8839b151430d861f05c21aac10283888323151450a881d08ba298419884f3157a0dec1bf847f040a2b344b68beb0622093c1c4858b04b6160c1bb8067188a05c20c3c54503de180c17041858a8a1bd41704147901e04ca058ca15103a002402283e50a8a225c1b9889511222da41e585010c36180c06b8963074e278419882dd06fe25b41298ac90d7e2b341b684910b06268c1c185eb11f5002600487d10c1e061405880090fa2253c50a881d0b2621cc30786fd111a107c3348187130a0e0c1278a6906a610444418146830f0024058860f0fa2061c4ba82ae830f151430786990fa2253c50a881d0b2621cc37e870f030e11742d7837f061a1ef20c3ca3105662a0a0c2cabb12ea0aba0a3ca85101502c6004894f0fa2164c3078a15103a009c20382b306a606a40588912801300240df414382e60d3411f40098a8a002205ec17b0bce0702056c0d103c10026004808991221e1a004c2ab142a12b4004840f0836107437a808907fa022c57181cd028e0b3451f8653015e0b1a044cc4f04a2130406a800b0012106c20e86f517b6388c2078ec5103a28544c2824f007a144471c8e631ba63acc256847901122acc690840903d6352c2ff8323015a13a4268837b1e2e01843ac856b197a1654148869b1a321dac5738ba316ba1f746ed88c31bea2c943038e45088a18d472d859713ba19144958ecf1dc220f42658edd1d963ae41198e571c8238b4175828f04762eac5ca8de71bdd02b62568009130a107420d86f501122acc40e8a15049e140439a896307d60ffc056881d142a002420d841d0dea1cd41f583ff0a02258c256898501122acc6908bdb1c46103c762824f0a2238e4731889506da3c5c35f8bd3055a11f45398a6d0de20dfc05e8dd31a9610246278251098203546858d171a5a350c5d187dd142a1afc0ee800b0bfe0c8c01e8eb311e6268c6f38df30c0e111431485970c8a183c0a187ed0fc21fa42978cd31c12336c59281911c8a2b9c72d8b5d13ba376c4958def1d9e2e54183414393962bac34087bd098e1a1a05ec0730bee17ac04681fb074e16443ac821e815b02b440e8a15049e1afc5e9847d14da1bc41bf87d90b2221cc08c8105110e1c5c0c28520815b2fac1c485f1137618241bb4089903a285412786dd01120dcc1bd812d03fa258c5f587670b19022650a85010e6a258c1f581430259002600483fd0116034c1e78ae1095a2af44b6881d142a0ff4069855307fe0dc41b7844b011225b436e87e7071215f45f54089956607ac0c3838917d6030459d808912c2256c33c83090f7a11745348a6d0ef61f1c54985af084e286423640898be2)) (q (ReplayFast.packedGroup 6 0x1fa44ac87730c1a0a2450289f08e170f941738ae28e13212c54f4621914e257c051831b1876192438486210c5e192c49c885107ed1c263e882828c43214c31043f1956a0fc417c83fd00ca02bc21a4705971e2022381cab119a2153435746fd80ae2e8a229ca051026114a37cc84706211b9e4ab8734873311d4596839880df0064010806e8dc7116420f415182a2149a240c5930fa212040138acc8dc31f243eb8ac68d9b28844fd402f929e20743588c250e4a07ea016c02f0059138e0ae84e3005115ee412857a86770cec7264199882e0662365c3e10b49181e3038de71be51b1e36c83f28d7b033409645d787fa034c2eb434f86360d3a098c3650261175e3bf82ff0bad078e558815b03c51aee40c89cf0c051ae617e88490e7a2ad2359c89112c91abe66d8b988d4b0f942d24423817602fc0618771084504c63bf8388824f049c09884188d471f9c3df443f8fe217d421f469f947a070234dcd2d1a851a664eb89db158d00b6016832e89730be425c44eb910213aa25ecd0b081212f232cc5e10cb104962d0812489471f5c25141d599a62ac45578cbf03a9096622c8258885b261425d842d138d1a5e5108aa68d2b281c4fb469394c22dea343c141124a2dd44cc42a592da1a9c0fd8819159106c61bb8b5503f5063641181b1031a0a92342cb090e251a0e4268b0884b31f3412c4189831211f2111cb31027a088a33fc67f156116de2db8aae81631f9c2fa80b08c73037c06487128c6318e4318827a82cb2acc3f385f502c91a0636b89d112da270233fc4b3036919f655886d517790a7e5f78aba82ab055435b429b853e0a6a33acb21156113a60fb811f09d119a607f8b7d00dd116e2ee845a8cc7083c109845d17c112e617e8832850f12e4143465d91b214aa31ec98d133a1c9421387e1101e1a4c3404627956a379c54e860a8c272ad46f38a9d17ad1826347895b0d01180e4ce8b51133117e64248a0504d117b63f480c68bd323cc47686808bcb2a143f68a1f15d511de23b8aba8bb712ec519433b8676393a2e2c33d068601ba0eac7db03a9170e5108b208b83164c1d842598bb609622dbc5930ac1116e344890d08b516ce06f80c901c22a2420845ad909a16ae2c489ec8b37258c2fa878c8b2b214c12d44d3881e134a1d0caaf0f960e822c6c2bf0745161e5458a7d0cea2aea2c1c6c90ac115f6353896f132d15e65d681f283873b3c0e140778fca01da21fc43f06fe169a2afcab10b3e1cfc1ba44c79302131a015c1eb00550c262fa8a89061115762fa895f0fce188c34044eb8e9e270c0e8447792ea11da269c48909a513a6454831087732acc55883b90bda2a2436f85ad0ede07ec35388231391134e174883085933acc164447794c612821e5c2f103210c9620e837a85173b144d3424590c207e2116cab114420b120fac009090a2aba0e5cabb17f211d2003c1cb000d07263f287c2835b253c5368a110fae157a0b5c3650495054618d8150823721c41928aae81f710243ca8ab2812b183c2ee894f0d12022e2c987d10cb1013653e804d112a1e245308a3a809b22542748545012a0134425808a809b11dc0264095912a2ad417c804d1096225455a82f9009a03ac07d84e909d6107420d86f503fa0e9c04a856d0bee20744c28a610a8a2f6c39a83c915720df44a883e912c61e4453e8683035a2abc50a8271142a046a045c08b156902560fe83a7112a107420d86f514c213a42a285e3012a147c2e287351569013640e8985009a241459d404d89d213ac20e841b0dea05ac2a28985048a2abc1e5895107c226c42f1856d07d20f6c026862712be24e2026c04d035b258c27484eb083a106c37a856d0bee2984269898512222acc0fa8405156206b455a817b045a12b41fd823f042a08640e481bc848b20745308a15126e09141e5416b883a106c37a84e90a8a22541e583e512a220742ae83e112a2207453087910af2106c55786eb07c2254440e8a610f22261428e8aaf02d60144145455d940a21d21e5c3cb0c4615722bcca150b2221da145c28b17a515761e5889d07a915460fb85a102550b4e1698ce501aa23dc65f8cbd1616339a292cab3151a14922a7c847184d00ce0198aae848b0f9412242c787b62e5a02cc059156905160a282c681130b9c04442df929e0b7a112c2251561152e4488b368123005404845438aa22ad229ec89116a514b653986c6862325c4188421f92aa087a242c2e909090f1e1e38aba8a532cac55d431d85e20c72290c50517bd13c649a8aba898f224c40844b1912a245a220cabb088213ba250cabb0aba2dbc278449394ae2aea089c96302250bfe17d875883d31eb461440cf83d2033a068c2ff01a10bd620a82f4819b225c0664291912e1af2051c291146d01f62a282f117e1007e011801f03a1018e3af87cd0f8100c6051803100f9012e0258063041911a635381fb1046247a040c153003a2acc0408468892307b422e8a41062511ce4b789ee86ff07b41bf8a4509dd08de11b8aba88db2974552446394d229b4563434d903a094a0a8c151069911565038382889f14b455d442f95762e3c38744238d9a1aec3b143f78fd20efc4ac423b812e07a410541c39d660fda0bac23b038605d2205c54307f60f4a1fbceb907ed101e06f80c9144229fa202c5a10c3e11ca1ffc17b155d0fde762803d1439) (ReplayFast.packedGroup 6 0x25b40c78b291c8a18d42cb86450b9a091c2e784bf1dc23b3c495877d13b904de101840c80df2ad40558ab3157607ac5a5806f05ce04dc5598ab507fa2aec28d81eb02a60b9c0548a7106e2051c26880ff073a017c0888131053d051e55d81eb156a0b9c1fe851b0b5e105c335855500be0e74187853d079904de1c08417082a14f458d40ff9566146c55a81eb06820cfc19e827504fa0202037c08901ea30ec18d84c101aa34643b58d2115661f3457382ef001617f419481c304ce1f443e487d7021a38e4055806f1c4611142888ab5068a379c2f280ff1be638245928e451cb605e40a3816b007204da0bccee91c7214443148f1713ba0d6c5e3416b957607ac0bd8479156213bc1898a21151611744b68b21080e11644a7881d16f62814506842713f613744ad885d0ae504de5598ab50156051c55d82e702f22aec0f587d104ce081400b8919083a291c146813712ba161c0ae87e914422c54591802912da2c840b5417982f2106c1e180c082f31224020847e82d70db4576414789120b9c55d8ab706e200e41d3804108fd03fe4da8d4b16b901be55a82e707fa2acc55d81eb1e2e14141fa806f0b8a1c3c606836507ba26141ea80dd0212036c6a5844d066e27845ae818f10523ba44da842d0bca184c4e5833b049d02ae6f3808901ea30ec18d84c101aa34643b58d2115661f3457382ef1ba61f746f9800b0bfa0ca40e18e39021a2aec3e882670a22051c2a28d4b16ba213c312862901fe2acc55d8ee9156a07ac78b896d031e14cc41a8ab11c4609dc0ec815b00ca13c4055867f02f219aa0a3cab516960ff429e85111bce022407a8c3b0636130406a8d190ed6348455987cd15ce0bbc6e987dd1be6002c2fe8329038638e40868abb03d61f5c3e48f1704ce05ac7748c0b039e376c4278e231bde189459286291c8a396c4ee835b028e2ad417c894f157607ac1c28aab080203a420784a506e629c455b837b08ba140c2aa881d08fe017c2b588d50906065c1ce832f0bc60b3410941478bca3acc4b6803d1256051c1198e571c8238b45ca8dfb1bfa1b94297888908c627345bd416b9c72043455987cd1a42022457387d70f9203d461d831b0982035468c876b001617f41338d4b02d6179207fcde71bb637bc6f9884f1dd22ad45598abb03d63c5c762803d03e603fc5be8bcb1c460b220f9cee9172a2ca47228e5b13ba0d6c32285cd048e173c25f8ee11d9e0cac119896d1cae14cc7208bad1c5e07cc59c41cf85f22aec3878365083a106c58d416b85de0ca40e18de71ba61f746f98b5d109e18946ed8def156a2acc55d81eb1e2e1444314816b0a36054c2948eb31c46281440e8597164a391472d89dd12560d7475c82331cae39047168b951bf637f43728bab1112137423186990a2e26744c284d682d70bbc6f38dd30fba37cc5ae884f02d62ad20e1cde7156a181c3058b410fb9063e41f85330af104367318b4b0a7902a655a810d01522c5a057c4bb14420a5401f832f1562113405785e682d72d746ed8def0a2200f47598ec505de0ca45ae89b50c0e2aec0f58f170552093c7118b950a0a0fd433441479d8a19140e141319566146c1d740f58c5e14f407a40f9827e00aa07acab507fa2aec55980d30f9a099c2048d211a1617ec2ff80890fa232fc47b80d51a321dac6a58ba306522b9c5ae89b50c0e379c6f9884f0c4a192432586471cc62bdc07c837306ca2c9c71c8e2302d6144459286291c8a396c4ee835b02622aec593836f06e22ad457b83fd03d63c5c07a83ab078a202410680c1015a08f440e8a0500be3ba44398147178d04c61e682fd13d903e65598de71a96348404487cd15ce2d7455d8ab515ee374c6ed8def0812342c2fd85ff0fa232fc47b80d51a321dac5d18329136a181c6f9884f0c4a2aec55987cd04ce144457b81eb0c92192c3238e390262081448c818f01f2188429088971599063e1e882fd13d904c655d81851dd22acc0678e6307fa034c0f58f170efe04c41e483d11c4603d41e2818f172a20d20a3c1470739063e1ed8541156607ac4b48a9d058e02a42648274811302243e88cbe81470d2417040898f9a2ad4051831b18760a2455d864b0c5e0944627808906e62c9c0c7870b12be212449c418f85122aec0448b2706e6028c1288c4f07fa23dc18d8c3b0c9619243e88aaf0506034c32383c302d6063c07a83cd05fa27b20c7c36f063630ec0c7837306ca259c18d8c3b05fe334466d8b99162620745e0418f8e0a0dea0b5c52117c61882044c2890fa202241418abb0a8a25b4299408985122aec3e882830112028c1288c4f07fa0c6c61d862f05f6140429e408996c2028c1288c4f11ee0c6c61d864b0c7e18bc324828915761f4455782830fae1f24323847302d62aec069801301120e6c310416b82d61e745cc8cdb19a2183417c8185074e21242108c1e82d70ff455d860d074e05ac277843d148e0a020b5c7e91576034c17c8185074e27840b588e906fe288424883e7103a1c2429088d7126624b444f8257183a21ec2ad86ab039e14d40c7447387fa034c2da84df079211ca310ca0518391836510896d0a6111ce17e89ec850302243bf82810a010a2644a862101460a241288c4f063630ec325864713622ad406982f914aa298423942898fa20a0c3f489590ee61dc456680a3063630ec32487d10506))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc4b6835d01c60f0c2f28c030c3e21342c2840304b60ddc2ef85eb00a207140f982f907c20d9427c83d70816182a0f9c8cd03e622644a3894d13d218f2305c4fd074903fe557881d052229cc3e586c901fe28542338994849711dc40e8a7301a6092c55a8a050d3a0d7436082910786290c09682bb0805092e1b2824b15690aee48685df119a07cc44c86e684eb0aec55940e78a2a0be40fa841b01cd09862a0851904e9071655781c504c22ed2275c4eb15dd090e121835e86831f041a0826883a31d3c44081d084b3183c06582588c0f25dc01a450b8a160ffa2ffc75b1859171e01180210a1d131606f80e114cd006e00c801b0a1d052e2e3814a88ef2aec3af847683a32a440e841059ba62cfc26283fe81fb041407e88728bb3277478b85d8894f129c20781468bf71cac4fb455385fa154a2f7c22704560222220c98512ea11022d2ca73103a1c9449d88910e361ca4356424b85f2092a0a3c17b028d137e26f85a48bb71a9c34b45b5977e15ba2b8c1971c59124666d849084b3037c12c43959a4215c455940e38c1e038c1ca445592da1152071c5b50f6e197c071442185f210822e4cb9507fd154640e8c4681c728141ae8291103a29cc2a880e31805171637a8bda8b77281423389f08b6b1f343e045af982e15e2286cddb0a19166e26f837c8ae32e2c2b8458b97162efa0adc15b09660222286c3e70a1915464a785508b0f352c2b74583973a2aea272c41519a22ac46278c3b0d22130c27245479566348420485468af32fcc42184008ae710244a245719a5215be2048aa88acb342c26341a1955e285439d87f7034207ea2b0c55f0821156e31185ba8aaf2b344f643c18782398a164c2c91a16015a1eacddb07a915463e686588867019c2194549955e1fdc0fd85910ac914d653281f6856f2abc3e582b68a5f255c1e6452b9bba1312293c7e71499145600482ff155d020e259806507fa020a27bc94f1361139662784f709c9051e24481468a1f2a7455a44d58a160fd21b1c0d706c5133e26784d50a010d5618d8703197d08f611e8354882b334420a44eb89d62e22286c4010a17379c6f745038c1e223a272cb8b00aa0e72271c4dd0ae5095e12b827a86370c6c5cc8afd14be0d3a044c0891561137e1738ab4899b2e245ea44c99516146c4e344c7977e2aa41da84c18812108a255cc4f0d22130a248cb9910720942239cb8910720eaa22fc5eb0c2910f650a877888670194014442d8fa21f0a19dcaaf142a0cea1a8c95f0cf5050e0a1835102e50b865d181c282870b840a1442b956a155c22f81e08853146c0f581b4884f0d3c5c4433b8b160cea054c0a90add108e68f8b88882f2acc69084091a5230aa128c25117322bf452f8bf4882b0c3c66d8afd0e0632fc5fa41d9873a2e2c65f854d03b232f2206c81d14e62b4438643378bf60cda0bcc1791561100e426868485c70c3c17144019c162c921ffce0b16510fd6705862487d726d430343e7936a37d21edc7dd0c0d0f563ee8df485df350417743b59a822d72169c2d31a2d0ebe1698d1880170b4c00540d581aa345a1d6c0d50015046e08d850e8757046c293439d8236345218dc31b0a190e6e18d84c084a309442864399956202ec06180bf14421252019c033156104be1f0812e867f285419f4245948615420dbca21036d060642482448277060409d413782fa04da0abc15709c50e2e51085da87130ff42cd428d81b60a321bfc39915750dae4be842286cf17bc3b385c882ab079c0aa435d908e131a1a4c8930955097e2c8886f10da097a1a0c75d0eb62b3219fc6c90d4e2074539899e86232114452831086772abc3e58582866f17f437e8298861f094426042cd95663484204869a85932acc68f85150d350b1e2fa8a890f3d0aee3f3875685530b4c685800b1a2e17f214fc519047d0a5600483fe851b0d9c1d6428995322aba143c0fd124106de14a84bb156206dc58285da85031f945c6410395620e4436d857f02061d1213fc09f0a0a09aa13ac27f08060a1a135c1ef1011093e1278ab084cb0bc41be424f94420e42122c2fd07122ad2119ca010a5508c615d8428845f05042f1878304d5080e521897a831f2ac4259815b031e09dc032838a83e729cc3a3418b9126062a0a5cabb112a2a04249413b8276052c20e857083c716843f4871e83b31f6c558416f95ba107a0b3c16702de11f2087c725021d073e4588aba836b14142a2840f09f5065e5978de70a91063e55880650966078a0bcc7af0e0207ea0b5c50b04ca0f7c1f54153931213920a3c2f10a8a11fa09bc41d166104c604f83b48223203432a410d8ee213d2084ca150ac503fe5578a150b16158207aca1913fe27ea055c7c90cba1b82054c7a904822aca048c373112a0c4a044c38b036901be20e841b0aa90076055808901ea30ec18d84c101aa34643b58d2115661f3457382ef001617f419481c3021a1f440378ab5068a379c71c8f17157615146a58b5d136a37cc7048625028e2ad41738abb164e14ec2a083fd156607ac28d8153015200745598ab505ce0ff428d81eb02a602a459384cd01fe0e74084805f02220204098836b061a04dc0f0401d89e605ac20b8ab3156a0b9c1fe851b03d6054c054801d00be0444335822f012210ac122416b873a0d0419e8143046210cc215832e828f3b1401e8ee91d66) (q (ReplayFast.packedGroup 6 0x14cc0c9884d108e262471c8dd30122379c685865b032a139461d839b01aa142417280290fb625b42998cd309560bbc56983ad0c0a0f6c0588e631dd21f9c3078691189e352c3df85650fa2376c31e8cbf175e30847598104832727e425d81930cb60b9405883c706ca14143f3860f00ce0cd41e98227044208341c342279ba630ec1cd8d0b075a035432d819509ca142430282e500521f6c048896d0a66334c25582ef07b6379c56980b11a96144471c8e631dd200f47628d1f1d66150a0c9c5ef092d02c62fc80918cb605ac1728195005212b40bd83c706ca281404883d70162064c24b8519044e144c115869e83d3379c01e8ec50af20b543b085dc8327211c4268b9e816314141b28029012217d41e38a8b0fce183c502806700b6018419a871f13c2111c56e868b03fe012c11081e90a9e16a42d3878b032618dc4b540918bea179425683c715161f9c307896d140a292c5fd855d06a217bc50c80b10dae026c3d388c480530f1c54587e70c1e25b45588a210dbe00a45b98067039a02420cace3905ca19ec32d81950622374c6858c3b08d632fc18d8d130fb6352c4b6853319a60d3c2b28e230736035402b8ba31dd20f0c73183ad06460f6c222803d1d8a3acc34b431186ba17d454482f9095a112c0398677079e2e7a0cac2e5032a0c441e3867b00ca25b4502865b0a66114c17e84b9097617bc24b45439a52342c2b28b890c69125e59a8589073d114e6e982e5032a0c446f3865b0cf6352c61d839b1a1603544b6853319a6183402b8ba315a60eb419183db1a263ba473183c706ca14143ed83fd007a3b1456e8af31d6638e42298cbf069e15946ed863d1bde1a6428583870a8608345c482211a3d114e30785930fa2107c22986a30cc20f3c4c4431187fa0be4037419585ca0f1c545867b12da20ec42489430c1e28142fa895f062217e417c844b0d0223ec5cf80bb0b122c2432f8195092d19ee3f383fd05ca2ac451086df086602422eec9dd1c5a2bd47208ee10903110c33d85fc88d71b74240406f8e1e01bc223409195621f943ba8a21097225b42998b1d0b8615dc414832f08d61c3c40e894f06ee17745e088d308ba0242058c95f0aba250c2fa860f08b202c440c882b126621f227bc89509ed1a6e39282de8d3314442ec46979ba6143428885d88d0b050456541af929e2074502871d10fa0ddc0d7892711a516ae4a7897712f207dc56685aa8bd32a244b6894f103a0634514845903f617a45e0467f819203f41ac44e58d22313c61d8d1303e6139233dceb90cb119d64af87108cd7143c5f94669897612b433a46679d723b8432c85fc8cbf206441588728cbb17744694105807a3b1408285d90a21196e55782eb0d7e120232ccec5007a1fd2239cc3b189e12ac23946558c1e1f4447845598ee622bc2ac4187877e061a31acddb0c7a0b5431a439f95660d7432a86bc85cb1f9c5c640fb9a1632f418d8d13155e046c17280fa83a300741cf40fb955222ac68584c7155203ec0e8465593122f92325c6110a790b566f383b50fe6150a00fcb39003e0b520a6c83702991926566826885df342c5df82ee875b03541d6464780ce04a2266c2e3099a2fca29bce2d0a8e20fa20cc5eb0831115e5588a21129e223c3fb8537167a127c2cc84590db6262c2ea845682a3376c6f38def02a1115e471812c83672ac451087e50dbe15fc5448ad90bea288c30785e50c12262422b82c716e606cc3d586e1119d15e65f985790b8e006c5998aa88c5f33443178ab0898330ec26042d59876313c16a41519a1630ec2a1869102a112ae61d84aa8c7f019c24a463d984613541a28840899b342c2e3801b098a2ccc5b584cc8ba716fc2e9411d823a07ea31ac50b0bb11306627869102a10bbe61584c105dd052e530814a8c5f2abc65e854d084d0b7e1bb82de8c4b141428d836516010b5634882d487b33b8401e405587b218942da8055023518b650389f68c4b15bc1ec42d185e20b421eccd1f1a522acc55483d9098d0d561cd83548c430ebc3b5461594ce2e522e9c62b0886165c75c86671d963b8c2e945cf8b0a3ae41e885a50b9d177e57a8ee90bbd0ad615a81fa8c1b183418d42499dd212fa121c2490485184e77084ca8613229418445fd89960e742fe401f803e143a2d7c3631c5a16ba306c8390d5d182e1b182468ba70f442e945fd86c60c620f9c251107207ca2ecc6290ec2165c2ec45df87a23b842e9c5cd0631173e77082470b9b12fc1b145af9c8212fc2218ee10af73ae42bd432b8656196a2d2c32b1da11616495865a8af724ac76845359c8e397223bce450c590eb61d685fc8017002c2fe44719e2a1732205cf150b9d0f4678b85cc873b3c5c2e943639e2e173a16dc5e305b50d0657c8ab4815725b405542ed8af607da111c4570a69079e0f3822284eb0034176415b80260d8a0a1c15b1561028e051814281070b9c041413b83de04ea08dc275023505ae243816a826f07bc09b42e38b5e2ad213ac31b0739092e3e78a091321039e07387cd140a0d020f9c2e31731071651089f6823f2f641e840ff888a18aa073c0e70a8a11da073c47701fe261455a881d14e628144ca86c10a2a0a4420d841d06f61bd408f83c301cd047e0e2811f0b4907165ed86e705762b3423840ff849609d407f817b14e60a4440e8ab50012281421084b10eda) (ReplayFast.packedGroup 6 0x376c6f7801f09660664426884701623acc77480071dd21f6c1e18e630a363acc288894f103a388c5028dd30de200c43928b7b14ce2e547168b4913ba14c45cf828b0a8e2bd459c85d2820b19bc11240078786398c2cb8e231ba614346ed87db109a1444685837306e20dbc1bd8e3902ee01843b0800713ba151c59f8e2d1c8200f422185851d720f442d2831907b2173205ec65b013a007c04880b1129e2074502803f06e6043c22e8aab140a27c2058c94f103a25d410f84f714c222542ea88dd121602bc0c780b1108e213456683bf14760dac4ac8a7b0f621f7c2c7829717a102c640e8a05021d02be44a894f103a298446e8a3112ea28140578847109a28ec47388eb0e4a1ec422c80fd062902be44a894f103a29844ba8a05021d027655a801f0a520274423884d015e207432d801f0122146c22083650a5202744268847077e183c2828a0507ee1bc455f866f0cae08ec0a180610c4902be1fb8ab0813b007c048851b08820d940da8a0513e1001e4a7881d17821f9c30785f50c1203342d58a05108e2b344c486cf052619fc1bb82df03f61c5403d845d14d229b42f1820d0416050423e85670e5e27540d4815d12c22b1c318864303761e94003407b929e20745e088e3019a1f9c3078847159a2624367829311420b7c3428714807f207450281cb08ba1c940d78b7a8063243432e401f803e2ad2014c8e307ee211c366401f9ba630ec1cd8d0b075a035401482cd0c0a2acc2048d21007a3b1432d80af003e388c288803f189e139434883c3082e34a473183db088a01ec4b68a05038a007c01f8e231ba630ec1cd8d0b075a035401482cd0c0a139420b83db088a14446908d29156610240188d4b155214343158ddb07ce0f0c7318691189e02bc01e8ec5001238e47598cbf0b2e0eac058407b9562334c3ed8d4b09562aa42a38ddb0a1a2cfc3158e2d0c822d2477489dd00120d6c7598cbf0c8a2bd44018ee10b7e1202018c03f003e374c01483c31cc6313c0578e391a9600c2037ccd10d2234845598c3b107e2e542e384c516d6115c65f84bc807f007c2888e23015e374c61d839b1a160eb406a8029059a1814690803d1d8a00fc7748de700de352c5d183db15a6111403d896d140a071203dccd30c1a344c694857900f62814424826880f7398c71c8eb30bb101be01f8de71dd2007c288894f1c4602bc6e98c3b0736342c1d680d500520b343028ab3081234844b6865b15620d5452585c31a26398c20b8d2907b62b4c2228d4b155215e46ed862b1bde1904307801d1c5a1ac430a403f87fa007c2888e23015e374c61d839b1a160eb406a8029059a181455984091a4200f4762865b05f2352c5d183db088a00fc3ed80091d6632fc18d8d131a522aa46ed850d07ce18ac037894f12da170c307801d0d623094199856880df334c1a78b890a8e2cfc7168b49064219141e18dd31cc638e40f4403f8052196c0578ab10c1e00743f487bc806300f476285111c4630ec1cd8d0b01aa0b345d18ab3081234841aa8d131a522aa42868761075a18141ed84450c5227741ad864502a238b4720844317663b842fe86591d663ae200fc0af1ba630ec1cd8d0b075a035401482cd0c0a2acc2048d210cb638e400f87db1a962e8c1ed803109ca34a45548ddb07ce135404e80290cb62acc00f8031015e0d941e385130a32303428282f902f612b40b5806f07860f5c51e803f00c2278404b807b04190276774809d19a612ac2a385f91cc63acc082409d92da28140e2407b8436085c0de406f8c1e25b451085c3080e1fa41ac80c700ce1c8c0fd89bf02261c42018cdd318760e6c68583ad01aa00a416686050cb62acc00f8d4b17460f6c057870f1a4209dc1468031078e14646068505013900c601883fd1ba630ec1cd8d0b075a035401482cd0c0a196c5598d4b17460f6c6068365015e34844b68a4b1442170c20384b900de2b746948d1306361b8c65f403199a618346898d29006217e4037403189721dfc018807b0715007e0148ab3015e0d9471c8c0d1ba630ec1cd8d0b075a03541668605081234844b6803d1d8a196c5588cd106aa292c51085c3080e344c73184b9095e105c694860f07b601bc62784c10fd211645ea8de7018e376c569813503f613546f78629040e07340b78d4b197e0d04577850b003e1d8471789dd1c820d6c221864517663acc333406f86ca0f5c7318e39078e1414204803d1d8a374c1fe806f15e63ba46a583df1bce2aa45698ddb1d6618f46f786990a160e1c5ca820d12d20a7a057c94f06ba16b459d409d80ca09dc1fe82f902f612b40b5843507e2112c051820d013a02bc24780bc816319140f440299a9600f476280290a220b940ca83c30fce183c71c8e231ba6342c32d84e518760e6c06a850908d632fc56d80cd03661f6c1778c4f0d2202c44b685c3018e17a2058c1d50a1a1d841d6860507b611143148e6313ba0d6c3228baf1bce2b4c08d8eb303d10246058884d073d00a6048865b05ca12e451084bb078e141401485ef0442019c10683cf012e1dfc10286bc8053352c17280911ba630ec1cd8d0b075a035432d819509ca142430280290fb612e45108cd309560bbc1ed82f91bce2b4c2b2863d1d8a00f471c8ee90bf2398c6ed8bbf0d22347c23982d50a163acc34c40b1940a125a048c0910cb60b941e3896d140a))) (q (ReplayFast.packedGroup 6 0x31a13ac0cb01be073408e895107a5096632285de82a721244f840fb9562334c07d40cd819a152c05d80c302a508ee3b081e913ba08ec12340fb8fb612da02acd0b00aa03ea124c2230416182a11dcaf50463082c1b1415b801a056a115c39b0c1a0d52113c415061e1242112cee30995088e770839c843f3b84212420b9dc209220f9cddd07cd07a677483d083cb3ba423841df984611da0eccc230c5107561fa8628838b0fd431541bb971614220cbc19707fd06e65ca8e2e832b0a8c55a4055832a01520c3c187157506d61f284de821f065408740af92da02ba0a5c14b157506ce4c48222835f129433441ad8ab22aea0d4c00f04e9065609a81d883270ff4513418f8dd6134a0c4c89115c105de20781f482eb16042ce859482df214c49f89fd0baa095a063c0c703ed05ae44a897514c2248a0a8c10b0c9905161a78655197d050e6728ce703be079209fc067022504d60f98354820b2ac4669810482373acc01e8230822330ec62786910755043e2b287db01f5041e40e8a61159104163ed8426818f1b642284007800e031c0f58ab30c1e07b43f387b8818f001c55d81ed12ea128453040bd955e1afc17540b194ba284425140af940a1b3204bc14f012d00a64b78a050051001e0038095957629f44b78a61112a124a03dc8ad0df100fe2218510803f096415e4007800e183c148881d14e6253c2f08a05003e16ac4ca87250d820ddc56688df13da16241b6403593a214b200fc58f020e044200ec4fd0a260dfa003cab51c72001c00e8ab1140a15144b681c4803b007c2888e23140a001c61d839b1a160eb406a865b1ba6192c2a28d4b1cc63ba4191896d0122379c00e8cd3007e007c7118c3b0736342c1d68dd3000e352c19180d519a6183402b8ba307b61114689865b140a15144b680911dd2192c73187db0a22379c569803509562efc26385790ec2277404a8847173e151c057883f1c5a3acc720807b16ad02560038a050a8a25b44f8403f8c1a3b146898057007a0d745d18b9f16760f6c5698d21088a34a431485790ec227741ad864507a2091c1b184bf1dc23acc57a401d940a024430781ad129e20741a985fb007e1fa442389f70f7a0fdc50d8a250f92007426e871f0d1e18cc23188d2806b2814048818f156600d45cf4091909a27c200fcab512da001c2a28a0513e200d44268b3b18760e6c68583ad1ba6001c6a5832301aa28142a2801f038a2ac4669860d00ae2e8c1ed8de715a602442048d13018e34846948aa90c7a376c6f7865b0a8214ec30789f1017a2e5428580b1109a00d42fc8e630bca1f6c01e8ec51dd2144404a8cbf069e151c59c8e2f013a27741ad864507a2091c1b184bf1dc22ecc2218e391c8102560d6894f0c1e164c3e880950e961ba40a688d10879031e0638847109a2e7a063c007140a15144f8403f86a62c3c01a8ba6803f001c5028545003e00fc4f8409d925214d201fcab3108e21345cf401f800e151406380070a8a14cc32d80070a8214ec00f860f017a1f6c6f3884d108e352c6858dd319a6063c27284ab098e376c6f78b95007e38bc59c8b9f0a8d00fe00f88491cc6374c32d8007108e213401f85410a76183c05e8d0b031e13946a587db19a612ac2638ddb1bce30ec1cd80d50c1a015c1778ad31bde2e5428583ad06460f6c31e8c4f0a8a28144fb8b9f1a4214445a489dd129e1a443ed8de70812352c6e98c3b134e02745bd831f11a2170465f40c7956214ca05ec5051bf637f42e3801b10b6028c42b864e816338e423b409d9d661514774803d00f6144204bc13f02e901ee31584430b2e173a01fc01f109a211c003865b007e213442382fd140a0fdc03d881f05ea06641df85450a0a281430783f713ee19bc0a1806103c226e40ff809714b205140fb407b8c1e06641df84e10a8a2c9c28289f70cae19bc0a1805b00c22f2c0dc89a703c21a1c11d403f87ee2ac200fc0070a8a28144f84007956a02744a7881d0122007c03d801f0122196c04e80b1000e00fc4268847031e183c3f4806e807f024400f865b000e063c04e80b1129e2074502803f06e6043c22e8aab13e901ee4c285ab0ef6135c5ff406f973e00743de4007803e024432d809d01623acc288894f103a388c2048a0518760e6c68583ad01aa374c62784e50d22183c1e185091cc6181405e8de7020a1fa4063811b06e638e4283807b1a42105c69483db15a61114037811b06e604143f480bd109a211c00f8091013a253c40e8a05000e3ba4207877b18a22562003cd0b0cb61394082809d017a183c3f480c702360dcc03d8d211a5202442048d4b1552007c0cc84b31c7214447118dd318760e6c1d680d50a12181420b83db088a18a44a7881d1782213442380b11d6628140038adb197e1a9c2c983b1031210b2037ccd10982130c5ea84cd0ec227740378ee9081e1dec34d406f8a2218a42cb85851bce374c6ed8def07a20c6403785ae8237183c08287e9018e02f4426809d003e024428d894f103a281437880310e4a2dec3d881fb06ee0db40d488d302be190c3df4105817a2134423860f003e024432d809d0162253c40e8a051562066408d840f070a1dec26b837106de3144082411b813a388c6e98c3b0736342c1d680d50cb613942848605189e1a4466984c315621f6c17783db088a14440488d4b0b6a143431580bd1bce) (q (ReplayFast.packedGroup 6 0xd5c71c85bc803b007c4b68d4b18760e6c68580d50d22313c09a805717460cdc2888ec5007a009c0038ab51bce070c256800903ea0a545578cbf0fb62b6c759810f003a0d941928e231c72018417180450ec206a419083c1076600b432289dd10522bd416287a10886390415a80fb163a151a00ecd4b18760e6c00f8d0b01aa1a44627813500ae2e8c6f38027156a002465f8adb021e305c0038eb3155e12b419b81c30c1e144476282f1007a011c06687e71cc6012c07d8b8705de07142cb86450136007c01e8ec5004e001c55a8eb3008e03347318d4b18760e6c68580d50d22313c09a80571746379c0048cbf15b6043c60b833703862abc178860f095a1f9c02580fb05de2e1c0e285970c8a144400e8e23056a38e4088831a813703d42fa87e7151225b43078027000e289c4b1809d179e1b5c04d40f59c460ad408889dd15ea0b143d084431c723902014cde70d22352c00f8d0b187600a40ca409b93c601f60b4809a80972a244b68a211452090c09f8bce808f352c61d839b003e342c06a8691189e04d402b8ba31bce009c55a8009197e2b6c0878c171d662abc3ed833703861444762803d1566151c5c382ef038a007471182b502220c8432283c31cc6277471c807c803b007c0f58007004e2ad40048aaf022e07d42328295095a183c178850507da0074606851907860b441eb8a3d033e011c4f0804b042e086c0e081bd00ce077a071c027000e186c30c82d0803f007c55a407d95ea02c2031c0270a8a106c20e8038803f10340318007004e0c6403e8545144e258c30780e3141e0f3c4b68a050d7617941cb8847102603d430189d1003d0c6e72089dd0886088e57a8222803f273431d801e8633038c2ff8c2d0eba27f437684e885d3009c003860f00fa289c4b182e481831fa433a4039800e009c1748b1b01822adc01c43158c1e17b20e9cab10fd2078c2d0880b03a60dd2031c06315750c46073855b15610bbe5c382ee85f7379c17142ef8b922d040cb42e783b2210c0ea42bd8a7e12a4291419b960e066a111c2230f420af2080cab10b3e040438f42cf92da176a162c223057b089415e40b1844639040588246857b0d8c12342b5970e0b545a08b7e851b0bec130cab1144207f431f8042847b03942ab416182ba0582118c95f046108d63858c4e84631844359422b95621fa42b0401d803a2aea0d6c7ff0569048655881210b620b3c20941938cd61d820a9cbf5010105360a68aae806b25b401a414d8b221262091cab114420af2088c51116910416308895f004e279435940af959a02ba014c02919a5025e04b81f880b3171c262805909d502c61b1844314d6184a005c3af001502ae11383ae804f009c4b68a0506ba02445cf409d92c60e245e688e08103162c2b780808107352c2c3808188460ed202cc5c700362cca01fcab11442288a013c02712da054a013c027140e001c4b687d1161a183c2c980910c0e218c432888d029a30943538998804f28144b680271576024405880070c1e29f403d85e5035a0efc04185bb09422864433885d10ca296c236865101561f244ad84e2804f001c17782c515662abc55a834518760e6c68580d5059a0eb42048d21197e0c6c3998c2b0652070c6f380271cc625b401e8d4b1552305c01f808103263b1471c8533020a2bbc5c3809d05de0b14559896d004e001c55a82e707fa0984146827703d6141411e811709c213640aa8123046a016425d8082813b3acc04e403f84560bbc1628ab3155e379c2048c3b0736342c06a82cd1a4232fc18d873318562ad46a58aa9182e001c1a2811115de2e1c2e48691189e0eb419481c30fb6398c4b6803d0a66334c0ca81b91d6638e401f422b940a25b4048807b1675077e3f48242810728144fb4027812a17e47118007058a0bbc013851118760e6c68580d5059a0eb46908ab308120c4419481c31c7201146a580811d8a0d747318de7140a25b401e822b01222cec3998aa905c61d844ee835b0c8a07a4123836304163acc57a4027804e0f0c0414027955e02f43e88593004e0a1a041c94f12da020c3e887930b261a542818655083e08cc0138acd143e1a9c346868f0d7e08c2041ce23000e0b1455a83451bce2acc69082ef061e1f6c6a58d0b03be151c5c38b7f081230ec1cd80d5059a313c34881350e6630ac17183ad0652070c60b81c512da14cc6698e63197e06542df853513ba0d6c041423188c610f2041ca0512da024401e835d0a222cec1184081956609dc55a81eb0a36020c04041df98762b6c0ef84aa845730ec18d822b03bf32fc0ef8cd28623352c5d1430f9a1630ec3488c4f026a1ccc2048d4b155108c6221823085eb398c5698bf30ec227741ad8b8304630cac0f482471d6608c2177c96d0a662ac2162c60f0f9a1eec3ad875d050f281432442498c2e2ac451087e90b4219f41ac4151850e05442cc423b9d6603fc11d4243944225b4590840706b108d6559835f029e090c11a423b8b2e0b120b0c1611561077e510896d0c5902762e481df0b2e1914288823a807f02744ee81df1c82165c01f824885d7170c0fd42e58d12106216ac52b0ae108c62bd8230838b14440e242c58ec2277412c42498b0a15ec12442bd893e2cf416242599d6600f412c42a3868e0db214fce6315f62eca0a9ca0502a50a4e23380c6844b3b7411240c79312) (ReplayFast.packedGroup 6 0x1cc42a98872816b2b3405a40b79566030c36340b58e4e0912058c90712b60e32054c3e5014b2ec451a405996fe016415a4087956617d404384050751013627f851309f6013423a409d940e158a04dcab315120e4c1f94087956617d420283f2810b28840b14063940a2632030c6a70fee07ec36a80a880bb24ec373405595621cfc07e837480a72edc287890d0f22236c22e808480a3021c05a80b71589012e55d8a81046d011e25d81208083039c00f403984a22ac4668854d02a500c6181818300a500a60288aaf04c6066c527401d804e001c00e802906de0dc4018801d004e001c0bb8ab480632ac455a818f006e2aba014c0290c1e009c00e800705e201045588ab505021294559804701d2012c18a83fd007205d4018403980722bcc17b82c1060a0ce2025c0270052010455882811566007400382f10852103c3078b610d86117444a804701d22ad4252896d00962a6c3b987710a95012e02583fd00722bcc17b82c1060a0ce2025ca31156a2ac4013800705e209243f483f704ea0d2440a81fb13ca1c92023c037155d010600e8027000e2ad40bb4029804e0074207800705e200a4510804100960dcc1b78371008e2ad4252818f155e0de43e8887f00aa2abc3e8887f06f21dec16f405595662a2436f87e5151e1cb4033811308f60b3a025c0291442001c013801d081e0b7428d843708762acc36f87e50096129c55a874d0afe019c55986df004e001c178843f065e05b404e404b804e103c16e851b15661f9421d84371442001c178896d155e0de45038ab502ee183c030874d0662019c1c181cd065d011e003802702ee2ad2020c027003a103c00382f106ca14a402082dd03e22abc21b843b0d420f2a020c7d10052009c00e840f01c614a427881ed03922aca014c027003a001c55881771569007600e8ab100522a6c3b88773015d00c64598b3a80530074558803100521f943ba4029803a00a41b28031003e2ad40258ab106f2011c1028027026e05744b68a211582272c0208ab114421864459893f02ea07dc2ea8ad504ae05443eb82ae8083398c3ce85111c46352c61d839b1a1603541aa805717460cdc0e18e39008a379c6688ec5007a2acc69084090e662aa4171876113ba0d6c3228eb315ea0b143d084431c820ad40a28546806325b400e8ab10b8628840148373156a012c013800705e2352c018896d0b860d941bb8a2106e6009c49f809b16c21ec413d86a708d211745b185d515822a2c36d84f302de0bb40fe8324806300c45448b1d0dbe1f9454784330082044a018ce63003e0d942888e2318760e6c68580d506aa015c5d18337038638e4022837106de2ad46f38ec5004e001c178803d15663484204873315520b8c3b089dd06b619140188aef0c5e018c02081908063398c2888e231bce3b1401e82b51c820a7c22182c51d661e82017c94f023900a600e8ab500960ff45588027000e0bc44b68a21014a007c4b6801d1562170c02a85111c462ad4013800705e2183c02583fd1a9630ec1cd8d0b01aa0d5402b8ba3066e070c6f38ec5007a10240f58eb3005e25b42e188b3005201740ba8b9b03a100a64b685c314422abc1bc8a07013611a45b28028805f398c57983c912ae037406d8e39074e011416e83310b2e2a2c3228407103a00c40fd8b1306f200bc3f2898e805f3acc00f896d0a2230ec1cd8d0b01aa0d5402b8ba3156a334401e8d210e662aa4171876113ba2bd416287a10886390415a8547069e28145e98cbf0e0e00ba052cab3163a1b7c3f2882908660104197405d912224fc04d846900ba1ec204dc891127e032c06f811c80ab007455a8027000e0bc40258ab107ba141447480dd01b60e9c1b0842f09f22a2c15082c315661b7c51089be8097352c00e8ab1062a1fa402583731442015418a896d0b860ddc51087e90c1e257c5fe893f13761b6c0a4405580aa2acc37f8ad91491012e00e8ab10fd22ad44b68a2100c2012c04d80c10aee029202ac01f007a3b1461d839b1a1603541aa805717461a445588c4f19a212ac02a8de706ca388c17183370386144407f8e390ec2398c4ee835b0c8a25b42e18373081202c406f894f023902c661d839b003e342c06a835500ae2e8c3488ab1189e3344255805505c61d844ee896d14422ad4762803d0aee34842608eb315de2bd415a80b0814b029455940c195621fa43078315156a009c00382f101be0b9413a824911da23bc15140a58bca25b455885c31442183c18a86a703f611a45608a8b14ee1b6c378898d1462280c0e9836c81370c544b685c306ee288430780c1020a08c4353813902dd01860f681eb0771012e4b685c30c1e0c54606804b018211a202eca8b0de1012e60682e908d1011e0138007156e2c7a00ec01d004e001c1788ab507e20ff400481f5052a194c557841b083a01745c7855503c20dec5fb80a50bce0c2a016c15506f500a61c186a709921bc200ec5111d8a352c00f803d18760e6c68580d5004e001c6278691026a0cdc02b8ba3003a2a6c0b587710ee62acc690854b156a10241878e63068a00241f58aaf197e1f6c56d8eb30a8e07cc6f38b8705de07142cb8645005206e4016800715361dc43b98ab50a96225453e8a2712c61e8c54d87710ee625b43078107025a2b3458486a6805b044471189dd0b7e2bd422187a1044a3b7410f82470236)))) (q (q (ReplayFast.packedGroup 6 0x5d465e82e300d6076c2eb8c4f044d058e02087650fce29943688241051d04e6762828b01b605a2098c1eb0a2238e40a881391c463b140e7412194d22dea078c96d0a65014e6fe885700a501ae0f5809301ae0dc42b6820d043a048200ac0270a2238e465f8aaf156607ac685801507ca013c035834502de3b1406a8e2306ca058c13f813117da17141eb85190472072c49740d59a9623dc06a82cd1746398c01380450b2e052c57a89dd0ec22fcc1718ad303b6374c11a825080a737f442a805281df009c08f80f101de05aa00dc5c700360aaa0cbc3db07aa1fcc0cb81d5039907ce1ae8989109a09a20f4c1eb0802172471185c700362f2a0f2c1fb06ee205c28b41d983b214420efc3c31cc5076e5598d210ae507362cb81cc83a72eac28882ca83a32ad40b980a30b19073e1718174839b28e40a541cb89162db20e4ca2f12da17945578a0704561d4423e80090fa61f1c4e5869513461e020e3cbe9156107065578263027a06720dec263038e2e920dcc23904e503ee02583e901f503062a2804b02b60302046c08d009503062a2804b06ca1414007813e811b035c046404981b20bfc14640078182001a00ccaaf00320122097c59b0095007e097801e8307253412540038006060c0f241a9927614ba042c0851561063e608804a802b004c00a8371036902de05d80b683130b9c55a416d831210c455d4159862e063a067c0cf009503ee29c80fa82a709f415e40e985de2ad203ec2b5156901a6379804b81d2009a01fc373039d00a602b833705c1007607f83bd003a17d405885b30dea0814025861b02a603fc1de801d0bea02c437a820501b2012c30d8069074e056403483bd003a03641d380ff156a16cc54485f50096186c1dd83b300fa02e455a8205003a11ec414803f001212b456f8acd155e168c12d86b7027a06ac014407d82da02e41028009159a2abc5028b090d6e027c4b681fb02ba01f20b6cab114420b5a0acc16d02b211ec4128989035105662d98ab103721bac510815883732a2455781230455054e1ae815302da02e4102828682a72ac40a986df14422ef44c441a98b7207da0b6c20500820d74096898903521a8a0accab10dbe2a242fa87e70afe1dbc0fd816d0f3e169c3b38159138906a613385e5151217d41b382db02d62074502896d035211742688201141a26744e68a93155e1ad40aa8254835320241178aaf0f8e09e20b5c96d0cc5054e3f38ab1058e1b7c51082d70afe1dd40fb816d03b5052e32281830416000e001824680970ef4025836f003a07bc37a404b81fe012a08dc1ef06f503fe1b981ce81532a241c740119132004417887e701520c9407f82ff00ce1d32054c985023608da008c48515620bc41f283c315c617d444c801102a607fc06b8111015210140a54153801a121455887e505e212240f086eb0322081441884bb15b20b5c4b681f70aee17441b3401191320dbc0a9816a801b0f0c1f282f1001a004407f80d903220cb41e641a399a62ac402082a88337334c55880411a160b4a001c40b00060d8a016c003005906560018222831f2a0455d4183800607a20bdc00305e905de001825882eb000c11d406f800601ba0b7c0030b0505ae6198aba82d3000c0e5416380060f1a0a9ca6115750546001870e8293000c5554145800613e209fc00313c104e60018380826b000c16e4133800613ca090c00308e9047600184ee82372a0455d410580060c4a061c003070901de557800915622a2c41385f5080a030c31180768187002455888270bea10143f3873507a601cc30d8829066a149c13784bb0da61b741b6813280ef2ac41848076813f10740aa407b95761dcc451844e80c717ac0584003800628144bf809115fe211c59d40379c7214445af4003800605ac559400380062abc01b8ab10c1e030a01bc003155e002455a4003956a03a40018a61112a0f0c2a282f9006e0ff4571818501a2133c28f84ed06f6178c2588808806f00dc53e896f00c6107409b815502ba2ac45108bbd137a209459d406381d20be4530803712de183c03d837b00c60bfc07f8ab100ce1fa4510871f1642116203dc54501d20be43078827020a01ec04f4105912a29f43d1896f0d4e1a4a04fc6831675000e5308895078603a42a283e106ca003c08e81eb0a0a027c53e8ab505f2056c1e983a712c61e8c4a08003156a002408d4003955e207413f8be7041a171408282170436088410e829b00060da208ec75f1535046e558860f0fd21f443de400f801e004418186ca80d707ac1a1833d00d5033e1b880ce822f0c4400f4037806e2abc55a854515361dc43b98975103a2984207811715361dc43b980ae822f2ac42108a17133a2b344d389fa821b03441bd4037956a002401b8ab0818713d408680c30ee604b2089ca43150e07da088c0e9001a004c06b8264821f2abc3e885b681f30efc55d40598fe60162035c17304c603e40354107878a07e2082c1410af903fe0bf80d9008503ee24388008093179c131817b0092098c0bd83ef056503d60a08a050d39023e06b808f06f60252016c04104c62aec2a280f513c20e9c01640f59576024c1b880d7011a083c10e837e81d3151400e404b957625d402540e7955e28f407340599a160162073c3a50345038e05381f681bb02ec11e40db88ba2dea066c43911a5030e426882e8183) (q (ReplayFast.packedGroup 6 0x129415f826f0746021401f400d9742005c2a2804b156a38e42888d4b00222bdc627841519a202ac0068d0b00ae2e8c1b28e231bce010c1bd81c106de0c9408d8ab1002632f401c82e30ec200a40228e6313ba0d6c762864517ea153407f87e907ca00144b685c3007e029400e854700fa00dc7598194802707045588a210025010e025801115622ad400b8af70fd215141f282f903fa036451a8047156e010c033835d0732044a023c011155e048c2a2804b156a00445578ab105f20f9406c8a3501fe1fa4002803f8abe06c2006c01115620a4400681fd050a04b2006c00d06ca2ad400b804b052203fc466836f00222ac43f4854502220be4002837b064a081401f8489009e2adc0c8835d016a067c2568046801b01bc0088ab1156a005c02587e90a8a00340f6802300420d7c1f282f90e6a186c37b87c3155e099c18e829d0d4a01e40ce406f80222ac455a801700962bdc3f4854502220f9417c8735104e186c06c813f08ba0a14148896d0bca060c5bd8125025900fe557833b07420adc1b6825e801b00fc1b2806f09ce0dbc0f685450096003433986fe80df2abc1d082b704bd00460258041002e151455a82f900120a5455780fb04c6207417f801103d6027c016837b08ba13fc28080f507f60fe40738a3d047206e40d280ed00a500460258ab500122abc17f8295095a0be400b8545156600441f88ab30fce258c0378067076d01be40e8a0512c60fc455987e70bea2ad425682f90042008c03288e10ece1d944148825188a290c53c809b06960cd407580e510f10046280812906de0074192837b023600440d482050d6e04f40ae81ab149e2a2412e8556802f188c29e4013802e004c55882630912013c37581a7148e1d0c0b040599a16020402c4069883612b40048147155d019655985f50fce23845f28a890d52209441181651486080c136405b81922abc0a681a104ce226a029c2091622084a013c7f303a500561bd808d03c1000e1ae896d002a2abc34a8a1f000608cc50281210c3a225c2f880b115261ef43f0849d130d00560018065156a2074502896d017207fc05f80f11562010401382ff00a617e42988e6301662acc03489dd002a388c2828a5102822afc23e88bf119217c44d089a311f9005600180651a9601bc078819b15620104685801500ae2e8c6f382e30a2238e43b0405380de000c029802701e22ac4020826300ca379c55a81a303362acc1668d4b17460a640e18c1700b61fcc6e98345003501be0788ab1000601946a580b9017e0104685801503b6262430040158172334c1418227189e187400a806e80cb277c03d405b83d20712029c0030172262405f8600803738e40ec40158cca253c2ea808a8007000c5028268800703c45588027159a2ad400182ff0179000e00d801517722b344268003013621246a5853b0a82379c73189e716ce0bf40788ab10082342c0cd8cd31c7214440298c4f044e015c0148ba31d6600f440e86bf0dba029c23e81db1342268c1458c170312165c0a58af513ba1d841718e23117e0ae2029c0f1156201040f584bb156a009c03280d307fa09dc225844d014603bc08a85f7143e286409086bf08fa2684039867912b619b454987bc8007212400d8d4b002a2c9c29d8541177212ec6f38ab51cc6279c42682fd01e22ac40208d0b0336009c141805700522e8c71c851100062bdc03283fd0302374c2268e2315a6011404d802701e22ac40208aaf04c607ac0678277014601a40db816b13ba053c04c81928007144471c88490036352c078819b15620104685828300ae2e8c0148027155e098c3ed8cbf002a2c9c29d8541177212ec6f38ab51cc6279c566884d05fa334c627809b17ea07ac2c58083182e0624029876113ba0d6c7598069007a1614049808d000605ac2fb820b0432085457a80891d8a016c4d989b703a201ca034ceb3007a165c2c2800304162bd4762828b01b605ba029cc17008207ac6a58d0b05c603a471185470a0a058a00dc84d030d005655a80f115620104685819b19a6009c4b685f9140a207414385310122398c1348de701f21ae46278e390136089c288809503d6015c6a580291746005409c801b0dba029c0ed88bf1c46073a00dc0f103362ac40208d0b19a6089c02b85f9012a352c5d180290a22379c7318a051d66009c5578cbf0fb62fd40408c170312165c0bb89dd0ec20b8c0748e230a8e2f6c0f98ba8802b03c40cd8ab10082342c6698027140a09a4143896d0a6202442fc8e6301f21ae4627822700ae02546a58ba30052026c0f585111c720bf42808963040a379c01e80750fb6098c17f801b197e2fd40408c17031204c400a814110be2f9c0298e2302f60b8c6e98175025e01a476240158bf2009c5028269050e25b429880911cc603e404a8d4b01e22ac435c82fd0a02258c03a87db0082342c6698c4f044e379c04d819b0052006c65f8bf501020bfc131805717460cdc2888e39007a3acc23e8bd303660a2c22e80150a8e374c0cb401b81e22ac4020809503d6144471c8205103a28144b680270dba1afc053847d04a626844d1828b003605c45dd80d480eb25b455780750d7e11f44d087a3039103e610280f11562009c01f80f906f60bfc05e40f981f2172a090c96d139a048206acd4b01e2066c5588041059a2e8c01e8eb31cc6342c669802701aa) (ReplayFast.packedGroup 6 0x10440c68028800f001c01d804f12c601441c88495148607f401a404f8a8a006c40e8a05000e0f0c558801103d60be4002804b02da14040d483cd009e019c2d0812d040a0dec012856b02e603cc07b816a80a30be400881eb1562151440e8a05000e00ec02887e912da168409686db0afe059c1bb805301fe135c198805d05e6234c307843880a70ddc3ec838d151617ac099845d054901462a2881d140a001c1e18ab10fd225b417c804b07fa061408f816d0352013c2d086770ce204b41c686db121a2424237857e809f20741ae8ab10fd2012c4ec8391092a0ddc05a81fd0a3a236c557837b08ba178c135400787862ac4025802f0b3e0ff457b8007091900ee44b881d12da00442a2804708ba1dec09985c3151610443d1818d12c606a401d4047912e25b4021c78f05b20a9201ac35d0022007c0f58545009600cc22e833102660dec10280b5155e098c0f34033940a207401980bb015d00ce096815f09e9007e4b685e5003615140258041022e060c1488a73006a18e4558835d103a28142a88b7b141a187c20189cd057606b406981e2803700440f5801e80230044558854500960f0c00d81ed0dde07c40f78ab500122abc2eb82ff00ca046c413401b956a379c0088ab100122abc2568545052a0be4021847f00823acc1e18e630096144400f8e231c72352c0d1801b1ba60c8c0cd828305922e8c1ed80450b2e342c68f873305fe2acc0028ad30af21d844ee8033009601040048aaf04c60f0c71c8eb3052a007c7118e63000a352c0cc813b027a3b140de803d12da191459981f9032a2aa403887f308ba1e3c0e9403386f600cc0ac811d0a0204142fa882707f613fc03982c3054e0ac425a852512da26b454a403380222ac40048aaf095a151414a82f9008611fc241801b00822814025881d04c603ec17f83c315660014006837b0dea078400a811d0a020414198805d15721f9c0ff80930bee209c1fd84ff01ba119c3318ac5157e01b4028824d0065010e0088ab10096002455782ff0786151417c801b1566107420d8325074e003437a80150a0207fc2a7834900ba1f9c2fb896301ba026a011c307155d007e2a2804b02a22ad420e841b0786171200dc01115622ad41788545009600240348aaf03821bd41e182ff06f9005e448844880232acc2f98a89016e02ba006c04b021a0612002c01b06ca03fc0068005005100360258545156a0be4006801b06e20dbc011801101a6005c55c811f01fe00140218053093612a400f40078232001a00fc1fb00960fa42a283fd05f2034c0d4881d140a03f40e38047156602b4102801f009d014e0028011001a006c0118545156a0ff417c804b01a606a402181fb002e047c1f48ab901fe04a4033805f06f60c941028a05008e2adc23f81c7003e120c5598153009f098c09e823f0422014c2f18520808f20741388ab1155e06843fb859100aa1f4c3e385750fd6221c14b888b08c6242c28e404380222ad417c802307fa006c1b78371156a2ac44b68a210b8606bc15f81290856019c0ab849f026e2aba011cab505f2004455880050fd2008c4b1804300360d9407f80050051010e0218011005d010e0fd896d13b206bc32340078216001a017cab10b3e1fa4510835d0732290c0804029818a032c01740238036004455887e901fe001401180290086004400d8023000a2ac401487e901fe2d94307845f020225b417540438f4625b41ae81790206290a014ca211561008e00d801115621fa440e80ff081e2814011877b12da267439289af134e26a423087d880470044558802280370044558804b156a005c0c282f90a8a14044b180230036103c28d81348037005c0258ab505f21514280896300222ac40c2801b0bea1014470882513120084163402795620a143f4801d14861684009808515c9008e55985f3151217d404388930151008655887e90c1e25b42e18127131d00761428228803707ac00b854500962ad42e380230042352c0068dd3002233440c28c4f082a002c19186271bce18845d18ad300363b1471c8ba11562398c288801d01b2003c3078e2317e61d844ee835b0c8a00a453983311a1626147598026803b005c2a2804b156a0be402185450096186c06b83a7027e117400e40438ea6388c021802117423b1400b854500962ad471c80230a22171c6f3800d1ba6352c0088185189e1054668862117462b4c5f9876100160c8c313801b1cc627741ad8645156229cc1988d0b130a3acc01340438c1e00a2013c1db0b86009c0ca4029802e15140258ab50022061417c8753103a1b9c55887e90a02258c002801d130a28842e1810103f60ddc066401d8a8a0474545800d103a005c2a2804b156a171c01180211a96374c0088cd1030a313c20a800b0646189c6f3862117462b4c00d8ec515621fa417c850112c638e45d08e630a2200140608eb31c46165c5f986450ec227740ca896d1442170c1ae8a0503a605e408083770fe617ac4dd81db080a300c685401395621fa45108100801b005c2a2804b156a0be40088ab1000a0f940888af70fd2003439a88270c3603641d381351516004c0068545002e044402583e5156a1cd406c83a7026a008c010835f15ee0be4252830d0a360f2c03b8ab2802725b451082e502f100360088ab10086012c1bd81c101fe2ad43f4802300420d7c17c8005001a))) (q (q (ReplayFast.packedGroup 5 0x15244e58018801b00440f580050282151400680c302922adc1a68aae801b0504006841b06de006a006c00d0012001455b8ab1155e03fc0a0818d103a0a2450a810903421d0434e81dd14da006200fc141001a106c00d401d88f204ca00dc545002207ac1988bd280331fa400f4017800a2adc5578141069900362a2804b000a00440a0881d001a1bac035845d17a5003600280110a8a2abc1298479028900260028294800f03843628060800b001c20d841d130a003400881eb000a012c0208ab50012207455782ff04c600b40f0845d011e024c00c8106801b2ac40118007083a012c2078545002e2abc1e18ab505f20034280896306ba006c2fa840513120084163401b8036388c003840f002e2abc0118ab5083a00442a2841b00960f0c0da8dd3001a0be42808963189e105465f8cd117ea07ac02680fb0dea2ae41fd81431a96002c19180ab03762e8c1ae8ec5007a3acc0ef85111c720f6c02285970c8a1fa44c283950a1a1d842e1802f13ba0ddc0ca89bb006e098416a80150a8e17dc68584050039005e1ae8007064e107401180110a8a106c025801707862ad400682f90a02258c4c281090fd2157c1bb89bb142a207402481e1002a01ac2fb845d080a038a00bcab51a96001c00d83271a1633441698cbd11ee1c0c02b8ba3066e1534011803d081e3b14759841b083a26142888e231c7200442a2804b05f2027400b8007130a006c2a2809d05f2008c00881eb083a012c20d86f5000a07f401281730052117440e8a1500ba029c1b68030805300440028007083a012c20d86f505f200940b9832703d60a3c50a810e802f063c0f08015189e07fc2fb87e9104e157c01c8bf5080a0ddc1f58017071a011417d8e630222224c3b0859713ba374c1498645005100c646e80a10f22016c1bb40299a42379c0ca8059006d008e00881eb000e1074025841b0dea0c94268802900220014025804100620aac01140299562001c192804b156a14540088005000e1074025841b0dea0c941b88301156a00940b9881d09a2136c07f81eb130a00a455a801b000e207420e832501fe012c20d86f5130a151408b832714e60aec1f18aaf01a200bc0f24029855600ac1478aaf0212285434e82ad08fa077453685491396081c0fc807f0e72007e557803f00c625840eb4007956a0044002854500960be44b6801f03d6001c256800908fe2abc50b881d02aa0bfc1bd802d06622a5455f801913a6217c04b400795621fa417c85451442004400f81eb00360d7440e8a05000e2ac44b6801b0096186c06c80d3005e00d444b8043112e012c069802f156200440f5896d08ba1dec09985c31516) (ReplayFast.packedGroup 4 0x7ac006804b0056001c2088a8b0039003e14888cd0025002e1e182f900221514025800b001e056c1d385050289002e2888e23078600246688001197a23dc5588aaf0a9a1abc0058d4b075e012c0c28c4f17ea06ec5d18329000a1fa42af82f90a8a14044b18e631c7200447598327007a342c0f5808101860fac762804508f2281c116896d05f6165c198813506ee0e0c3b08645151626ec2f589dd032a062c2028037018e14da009caaf06761aac19f4001800a11e42a2800505f20f0c004804b156e0614280896315622884008814508ba005400081eb0182004c3f48017017e093c00c861b00a1006600480331561005e2a2800505f20f0c004804b156e06145588a210022051422e8015000207ac06087e91486040402380091562001455b8545002a00045218011028a1174019401395621fa41428a4300261ddc3c287c2802b1514002817d00960f0c2e28011156e00240c2817f0ce6047437586f5028a11741318015012625b4502821d005e05ac15d86fa8027004c5588285103a0a4411480270d3a168433e80df0ad221a442c812a801b05040068a73103a281434e400d92da007c0068a8b000a00440f5801700390036006800502822adc55787d300320504008834d029100660048005156e2ac407f8a05080e170c40e81dd1332)) (q (ReplayFast.packedGroup 2 0x116a003c00100122ac4557800b01fe0d943f4855f001e0034008804b000e004c005800900022ac455780ff0fd2001c06580df007e243417c85450096117428e8a350c3600ca009c02b0482116a003c001155e002455887e90abe001422e8454800b00040048ab1155e002c07f8365000a1fa42af800f0022) (ReplayFast.packedGroup 1 0x6fc0018ab500160d940008009155e001c002845d15621fa42af8046800b002c1b2800100122ac455780ff0fd2157c0078011001a012c01580050482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000a0600008000400a000000000000010084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000a0600008000400a000000000000010084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000a0600008000400a000000000000010084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 100, 157, 159, 170, 187, 205, 206, 213, 215, 229, 231, 235, 250] 0x40008a000a0600008000400a000000000000010084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j9.mp hpred)
