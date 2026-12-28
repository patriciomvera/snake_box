import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14d693524)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1722844c889) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c668cb)) (.fork (leaf 0x102a03) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14a8e4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x73066))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17a2844e88d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0x19623c45883) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17def42a6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61d439863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10f1e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x148860)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da374688cd)) (.fork (leaf 0x18624c41803) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023846e8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1a228448889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x161ebc296)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a169) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19a2744680d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de2c45782f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1578fe)) (leaf 0x1b232463889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d452895) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1762744d893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc3382f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e891) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234466891)) (.fork (leaf 0x12223c46889) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15eeb6294)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21a433849) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0x19a2744688b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x184f022aa)) (leaf 0x1ae31c61847)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62dc59833) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1498e2)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xee1a433827) (leaf 0x7))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a26c4681d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15226444809) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622b45288d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1776e72a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021c436851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x109145) (leaf 0x1d6394718a3)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x16626c49883) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1171b1) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19e2444788b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2bb)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15229c52889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(start h 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f69728c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x13e2744d893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc568ab) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10616d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x10d18f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15deb4294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x17a2844e81d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x13a2444688b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1816fb2a8)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x156ea6290)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd219c31827) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x112a23) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x151872)) (leaf 0x1c631c61883)) (.fork (leaf 0x108a0f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x202384688a1)) (.fork (leaf 0x1822844e899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13625449883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c456891) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14c868)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61bc35863) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x11318d) (leaf 0x120810))) (.fork (.fork (leaf 0x104151) (leaf 0x114a27)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2bc53827) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722dc598a7) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152e9e28e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1de1bc35867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1121d1)) (.fork (leaf 0x14224446889) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x160eba296)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x12222408809))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x19a2744888d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1568fc)) (leaf 0x1101c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ca2b452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x111195) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15a6ad292)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0x5702e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235464859)) (.fork (leaf 0x1422744a88d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x13623445883) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17a6ed2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14e29451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x165ec4298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x121892))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1d239454869)) (.fork (leaf 0x1622a452889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10815f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1468dc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1b22e44c889) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d63346588b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63b47586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x19e27c4780f) (leaf 0x122814))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc568a9) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15d6b3294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744681d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0x19626c45883) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x154878)) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61dc39853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x12689c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762dc598a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 45 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x155ea4290)) (leaf 0x1101b9)) (.fork (leaf 0x10a163) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10ea1b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1736df2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x340580a012223846010) (leaf 0x124898))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1e634c59873)) (.fork (leaf 0x1822c456891) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1626bd296)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2bc5588f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18c7112ae)) (leaf 0x1a232462889)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1762744d88b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x20220438861) (leaf 0x11a804))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762b45588b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3384f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1c22844f89d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233448851)) (.fork (leaf 0x16224447889) (leaf 0x123896))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14b8e6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f636c6585b)) (.fork (leaf 0x17a2744681d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x19a2344580d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3945686d)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x185703604)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 60 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x159eac292)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d81d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1922a444809) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2c45682d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x152874)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021c434851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e26c4781f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2bf)) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1722a453889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1422644b889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10415f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc35867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x11518f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc56831) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15e6b5294)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21a433829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0x19a2444688b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1aa2744a815) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2cc51833) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x157ea8290)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0x5))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23646b899)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15224444809) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45582d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x176ee62a2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c437831) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1422744c821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b635469893)) (.fork (leaf 0x1a625449883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c456831) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1646c1298)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23746a89d)) (.fork (leaf 0x17e2844f88f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13e2444788b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e29c4782f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2b7)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1111a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153ea028e)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31823) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0x18622c41803) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2782f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846f8d1)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1181d1)) (.fork (leaf 0x1a224446889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e22c457831) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1616bb296)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x104169) (leaf 0x15222414809))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c6384f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x188f0a2ac)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1131a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x115195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722d452895) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15b6af292)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee19c23827) (leaf 0x6a054))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2844e895) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x13623c45883) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2944682d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x153876)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x107147) (leaf 0x1e63ac71863)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762d459893) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x14d86a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c66851)) (.fork (leaf 0x13e23c4580f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1181e9)) (.fork (leaf 0x1d22a452889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644a889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14685c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0x1b22844c889) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0x104a07) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d22e454889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0x15e27c4780f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15ceb2294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x79072))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0x15626c45883) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2f45682d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e6f52a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61d439853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa25449815) (leaf 0x12681c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62d459893) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1488e0)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x107163) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3446688d)) (.fork (leaf 0x18628c41803) (leaf 0x11b806))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x172ede2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023846e8d1)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b454831) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x161ebc576)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1b43584b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de37c6784f)) (.fork (leaf 0x19a2b44680d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18bf102ae)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d439835) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x112a23)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b62744d893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x2022043e861) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16ced229c)) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1822844f89d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e234466851)) (.fork (leaf 0x14224447889) (leaf 0x123816))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb656a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433829) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0x19a2b44688b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3946686d)) (.fork (leaf 0x1622bc558a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1857032aa)) (leaf 0x1ae33c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1596ab292)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c23827) (leaf 0x87))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x19226444809) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1776e75cc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1021c436831) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d639471863)) (.fork (leaf 0x1c22844e821) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e27c4888f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2bd)) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c698c7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10115f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69752c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13e2744d88b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14e86c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c16d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x11218f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15deb4566)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2444688b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x181efc2a8)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2744d895) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13224444809) (leaf 0xb956b236))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1518f2)) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c43786d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x103145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c22844e899) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16625449883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b448831) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c8e8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1ac2582b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1be2844f89b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x11718d) (leaf 0x120890))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2b5)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15369f28e)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17627c4d893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x14622c41803) (leaf 0xb5563234))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762bc558a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xfe1bc3584f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x116a2b)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131d1)) (.fork (leaf 0x16224446889) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc48831) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba572)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c6388f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1de2fc588af) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1887092ac)) (leaf 0x1181c7)) (.fork (leaf 0xf21d439855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x114195) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15aeae292)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33827) (leaf 0x6704e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x17a2844e895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x15623445883) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17aeee2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1d439853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1aa2644a893) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66891)) (.fork (leaf 0x19e27c4788b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722a452889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1422644a889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ee9628c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae34c63897)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1d63346584b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122894))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15d6b3564)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1548f8)) (leaf 0x1ca35462845)) (.fork (leaf 0x1e61dc39833) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc59893) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 45 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1566a5290)) (leaf 0x1161b9)) (.fork (leaf 0xde1a433863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x110a1f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x173ee02a0)) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3382f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023846c8d1)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0x12e25449883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x102159) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822c456831) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd578)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de33c4784f)) (.fork (leaf 0x11218d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18ff1862e)) (leaf 0x1b232462889)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2bc538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 47 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15269d28e)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1b62744d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a23346584d)) (.fork (leaf 0x20220430841) (leaf 0xb4561234))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14227c4e821) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a224447889) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822c457831) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1606b9296)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6388f)) (.fork (leaf 0x15a2744888d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15687c)) (leaf 0x10d1c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x10f195) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x159eac556)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0x5602c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be344678c7)) (.fork (leaf 0x11e23445883) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1528f4)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c428831) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e1a1) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2d459893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x63e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239464869)) (.fork (leaf 0x1d22a453889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10615f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(finish h)⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15e2b45582b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14227c4e899) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c234466851)) (.fork (leaf 0x11718f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15e6b5568)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x15a2744688b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1558fa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35469855)) (.fork (leaf 0x1aa2d44a815) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149862)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee1a433847) (leaf 0x85))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23646b859)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19224444809) (leaf 0xba56d236))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x176ee65ca)) (leaf 0x1c634c61883)) (.fork (leaf 0x1021c436869) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x107145) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227448821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x13625c49883) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1646c1580)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746689d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15e2444788b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2b9)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1171a7) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2e45b897) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(start h 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1546a128e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c6a899)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x14624c41803) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762bc5588b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023846f8a1)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16228448889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1616bb574)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x107169) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x15a2744680d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15787e)) (leaf 0x1a232463889)) (.fork (leaf 0xfa1d439835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1161a5) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b23544a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d452835) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x72064))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422744a81d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x15623c45883) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2f45688d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1538f6)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1cc31853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1c629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69853)) (.fork (leaf 0x1aa2744a893) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722c454889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286c1b4438187aa0eec1bbc37906f609ea1bac36113d20da650f828086cf199461a436598722bfc3bd40ef81da03bc13f43639342269413e4361987a279410589e886bf0dbc1b5827a86b30b7c168435586ea0dcc13d4351868a0d2c13f434fa1ce43da165c2cb1e410d0e1658f1e866b0b2c78e433385963c6a198c2cb1e310a5e14b8e38865f0a5c71b432b852e38d2194c2971c650c9e14b8e3085570aac7154325855638a2190c2ab1c4d0c7e1558e2486370aac71142ad855a383218cc2ad1c150c5e1568e08862b0ab47034313855a3812186c00b1bf90af615e8dac860f0af46d54305857a36a2180c2bd1b4d0aa61548d8c855f0abc6be42ff855e35ea158c2b11add0a961588d6c8537357c14d82a51aa10bf614d8d4c85f730cc46a42f998661baa17bcc330b0d04866168120809730b402542e3918e30fa169cbc70b961f92168c3cd07750b3e3c286d10e990b3634f86a1189d0b2e78a80011e2d0b26404880b101a203c14082c7931a264462741b1836230e2162c08100f50b0e55c8abb04f90b066028b28857f30dc3a68cb30e950ace6c28d87012317340488c3c855b38041438e028557387c71081318dd230e40988c40854f383c63f8e10854738ec71e815782ae058c61b870f18710a5e716828b1c5d0a566f68deb1b8631e46e2400b9b62002c15d82bd1bce0a546ce8dad1b7a002c15e82a91bce0a546f48dd11ba6370c6e28db91b560afc6cd42959bb2364c63b8d9480170b0416182bd1b5e0aec6d082b31b220abc6c182ad052e0a8c15382ab052a002c87a90f31a25002e0058d20852b0a5469742ab855634e2153c2a71a8d0a8e1518d56852f0a5c6b342ad855a35d2161cdb11b810b0615e82bb055237546eb8dc31b8a36c46de8dad1b3e0afe6c68d8518e6361a14dc29b1a760a0c69e429b853634fa15ecda30512369215dc2a90566363a154c2bb057a0aa4152829b1ac2358c6ad8d4f1aa2352c69f810d1a790af61588d7085770abc6bf42b385660ac41568d7285670abc6c042b19ad2000c6b542af9aee0a146bc42ad852e0aa46b2429785460a5c6aa42a3854e0a8c6a242a785560a9c69b42ab85560ab487990f11a210ab60058d1e85570a5469642a9852e0a946a9429785460a5c6a142a3854e0a8c69a42a7854e0aa487890ef1a1d0aa60058d1c854f0a5469542a5852e0a6c6a0429785460a5c69942a385460a9487790ed1a190a960058d1a85470a54694429b852e34c414d82a321d643a468442a38016345a14dc2951a490a5e14b829b21da43ac685429b8016346214bcd27052b30c4691400b985a3452004c0091962002a149c009195e002a148c009195a002a147c0091956002a146c009194a002a003c009192a002a002c00518be001a145c00518ba001a144c00518b6001a001c00518b2001a000c00118ae000a143c00118aa000a142c00118a6000a141c00118a2000a140cc33185e312a13fcc31185a312213ecc2f1866311a13dcc2d1862311213ccc19001509d65f6800a84e32fac005426397d2002a12dcb730015094e4778006846f23b4003423591d6001a117c8e9000d082e473800684132394003420791c6001a102c8e1000d080e46f80068403237400341ff915e000a0fec8ad000507ee455800283f322a400141f7914e000a0f9c8a5000507c6451800283df228400141e9912a002a0eec89300150766381800683ab1c0400341cf8dfe001a0e6c6fd000d072637d8006835f1be400341a98dee001a0d3c6f5000d0696379800683471bc400341a18d7a000a0cfc6bb0005067635c80028333181400341978c06001a0cac601000d064e2ff8006832317f4003418f8bf6001a0c6c5f9000d061e2fb8006830b17d400341838be6001a0c0c5b3000505e62d8800282e716a400141718b4e000a0a0c5a3000d04fe2d08006827b167c003413b8b3a001a09cc59b000d04de2cc8006826b165c00341338b2a001a095c593000d04a62c88006824f151400141258a82000a08bc53f0005044e29e8002822314ec001410f8a72000a086c5370005042e00385350009042600385330009041e003853100090416003852f0009040e003852d00090406003852b000903de0018523000103ce0018521000103c6001851f00010396001851d00010386001851b0001037e001851900010366287800881ab142400440d389fe0022068c4f90011033e25980088193102400440c1880e002205dc405001102de1668004816b0b2400240b385820012057c297000102b614a800081570a3c00040a985160002053c289000102961428008814709fc00440a18282001204fc13f0009026e09e8004813304ec002409382720012043c137000901f609a800480f304cc00240778226000203ac111000101ce087800080e3042c000406f815e0012036c0ad000901ae055800480d302a40024063814e001202fc0a50009016e051800480af02840024055813e0012027c077000901260398004808701c4002403580de0012016c06b000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8ea221c137027e249a1ebc39f144230f219ec583061b0cf461d42bb8e4e1ca413e42ad88863102155c2830a8d0aa6391871d04f9047e08f83d7186d02be03b80af04f50a9e4d689a904f90a5e7c3835d1f11002e1538571052e0aac1578e1d055a002c6d882a91b720c3414a8dcc80170c3414a82bb1ba237940058dfe8ae30a8c72342a79cb639642b88e49054e392a2b8c2af1c320c94197831985463912157c3190ae20c146f282af0576374a2b8cdfb060a37846ec8df91bda31ec6f54305855e373c6d882b1853636d2157c29b055236ea14dc3050ae215d415782b10ad60a6a2bac2b31b1515c629f8d988ad730ec2b58d5b0b0635622b5cc391ab6019c6ac45699e0e001c78445679e8200147a1456598763d3c1778f508aab404c54b90148a9330fc8468b532115151661f90b7178a42d2183d0d70526436215ed0df0012438215dc2a91b7e0af429f82bb1b390aa6183854505660aa22a2c53f1b350ace6c282b3186a02346c3454398763cd479982b91881150675f82271d810f9621483e5174d14fe6c985f11b2914f66f58ded0d5e1ab4140453b810601ea29ccbaf17622704214453794ca157447e89288a6b2f0c3dc8bae8a67155c3a74531987e081c1008adc8a5f29c45358c4e8a5b08dc140452b97e62d1459545298b8a1f92293caad0a4b2d0459745238c16153c2a345218c12182c13e451f967e2cba28ecc3d0b8e182c4f381ef04f9146e834844f20d5069661c877b034a05041404519987e2b8c6768ae48a2f06340cb868289ab278c61e41a5987213540d2877a8a2b2e9c67e8bae8a272cac66e8b328a1f2f1461f450d955e2ac413e450b8e9230da284c685030a141e348828089ff0fa41de44fd8cc630d2020c0ef04fe010406644fb88f611fc62644f998762a5c1a044f79316265414044f5987a230c52f89ab178213ba278cc3d13d233b44f541858d0a061434044ef93ca30f2276cadf187d12c650a84b11415138e04580c289bf2cfc47f8b2a89af0844637821489ab1ddc61c44d39f5e275c7d844d18f521e9462744cf8f4e1eb462743e593860f9225fc8fd04f912e63078a5a891720644098c4e885b1dfc65c877c884b28c45158280876723fc55c8b2a806323fc4944029804a00c4014804918820f8219dc33b187506ee73b8e8c808728546638a0e806f1214140403393da30f2018c1bb008600c461a8033006e009c44385ef17ba1b9461b87fb0ffa0ecc3e881c9047621cc5a38402837700cc61b8b470bde010c4438bdd152e0a0c2128a1100060e74140819910021f4420f8031186a1a3c0138037006630dc61d83e908621a1c30681bb091510965ee89bb084210a437387fa84d32f542164195986a06540c8865a837721cc11d4043806630dc5a380430066009c0128031006e000c14181bb04d1108e349879f113d09a661c8c37186a2f742f7826910e608ec11e81e5111a1fec09881b71876128c62042698bde2f7461c84230896073c20f87ff04d21f4411c44239872108c1348486839f073c61b4423987617bc54b8c35084a2f7461b89bb084210a421187fa884b109437685290b160bdc1f48430884b2f741ce8a110502066420f880102621f2c17c44238342108a0ddc7c9006230d40198c3710be010c01b8003004e00941418bdd152e183444085ef09721fec09881bb01d61a1c3478281073a109421044b9986e112c0e78802896f1b3436244b5986e1d743b28748895f261c25744b3a13e0a3c85044b1831a0fda257c6951555106e42f841a895b0a0445e89ec89572eac6738bb089530ef465083b8894f1c3459744a19f563f0224cd021051a408a247d0c1091d124e61d849d067512464da89bf0771113622690ca891f1134864448d920224a2241c4830d0d122e61b87550ec61d22244c76d083d121e11e8c8f047112161008203124d120e65c868888df231461f446d986e1d240d7874688cb119461b445d832611720e7c1cf03921d1222ec45d0501112e2258c3688d730ec24a833c88cf18242db446583aa07343a244638da60a02230cc3b093a0cf222fca7b14ca0eea22ec45d046a249a22ec19307f5116e5978d071659114e3c3878b189d11465168c4e889b431414890c68897068c0d2874488771d743ad843088731f543e9827c884326f421044378c66191c343443597fe3082200c78b0f0a10041ce8280886726d41cd8bdd073a20040d3828088631a046658682885f22143068680885b2f6c627442b83320a02214c7cf0f9609f2203c4071869067e0cf819d100906060c0827c87fb29941fe44278e1a2cd2212c711084706743a34421937609f20ddc1bb1871107e4028ce50ff9106e439841983c608ea205c19503920a02204c77719ae1de2203c65d1996196a202c1970501100e61b874719ae1d12200cbd317b2313a1feca7314f630f41b683ba87f7082c14043f9942633fc50643f784a60a021f6c8c317822b7a1bac37518790f964e0827c87c330ec19f8c9906750cfe19f8c3a87bb0fa461d43d78db230fa1dbc26504850ece3e4839a876330dc42f871707550ebe45b8928875730dc2ae8b470e8d0ea616d82d504f5023e04785cf18790e76505820514210e6e5ee87fa873330d4126807f018d0e5e12681e3047d06d60da8c3887172ebc6808baa871330d4045824d018d0e1e3308c3486d3) (ReplayFast.packedGroup 6 0xc9c3328e8e864f0c6c1938e7886370a8c18d8e64858b0a14009835505890a8e18982a31ca100be007800d050601741d4802e851b29bc14684ae800f219c003842287e32a5c1f845018f26075c2cc4467937a16f414287c30bd6119a279c8910b1d0fd654d858c84ef2f8c376409d84ee0272116c4f304590e9e28183f4869f14041d3422b8a0208aa091c50102450a6e14d86c085670a6c6ee82b30a9237ca189c29b06260d3c6ef44b38966151235cc6b90a891af625986bc8e031ae435e46ffa0ca41ea37ed06720f11bee83290788df340f482946f7a07a414237acfff06851bce7eb8fec8de33f547f646ef9fae3faa375cfd51fd51ba67d58fc28dc33e0c7cc46df9f0a3e6a36ec32b1ed90b2e77282ca8db73b9c16546d99d763b42365cebd1da51b1674a8ea68017002c74246c380163a0a360cddd06250a6e360829b1b6d1b066d98dca857b433c15e432fa19a0af2192d0cf21a50c6686690d2855f0abc73642fd855e39aa005c2af001639ba158c2fd1ca50abe3608319065e0c9415882af1c351b0617e8e568d7f0bf472a42bda1a20af2226d0c30899151685985448d7b42c42a245b3a15e16ca35dd0ad0b6512ce84484b28d73421c259456ba10a15aa35bd0830ad514fe840853e8d6b41fc29f46b3a08615563589032868740441a14335a01e0cd224cd00d0932155480d4499893240a2358c6af0d62401c2aa90168d63126481246af9fe21ab67ee86ab9f8e1aa67d986a79f421a967c585959eea159e2a18f5e86573cc419543299e5e0ca2190cf2d06411596794831e8a870cc42b285671e4e150c79b45678ace3d122b2c5651ea50b2e77b82ca862b3bd418a43019de60c022b4ceef05fd0cc635083310ad23bb42ca8efc8ad315a478546a19dae1a7e76186719d5a19ae74c86679d16199673a83279cc20c6e1518e4c862737c415942a38a920a8c193831b1c2637bc18942a3854638fa2a4cddb069f36cc6e342a59a960a92183cd4905490af61a782bd060e437215ec2bd21c90d3e1a78549060e436a2a4c2bd21c512ce259909d0a92424a259c4b3214d15ae2b5909b0a9242422b5c4b3214914fe29f90990a92423a29fc4b321450d0e1a18555203d0d0e24c902c866b0cd42aa901c866b126481543338666155480c43338932409a195c32b0666150c79f43338ace3d32195c5651eb50ca6194832b0a863cf2195c5671e950ca62b28f5886430c8419485431e750ca62b38f48864315947ab431f863e0c842a18f388643159c7a3431f8aca3d52165c2cb063e1654782431f8ad23c4a18ac343062a165478143158ad23c42180c3350602165478043018ad23c3a17fc33305fe165477f42ff8ad23c3217ec2fd06560ac470b832085fb0a8c72142b385660ca418f83151c290ace1518e40854b0c0429f82b305fe0a9417e856a8abf157c0238c348827104c6204663956e1b3c3e085f687bb240448383dd077112263b884888cc305542ba45a987a216a232fc3d1187a2f042d4407b850a01fc03d4533986e1e2429945238506148a25bc287096d10d602e8c3a8013002421a465d850a119a167c2cf186d09be446826e8a231e4c0eb8ded1bd61a7434b859901f230d224dc49b00120f9c288465b986a197c66083668a0b08ec644823e85270f4c149847d0a0902c614480b08caf1dec61c464d8f0230e221fc43f188118f6003889e8c771dfc61c46398e9e30da1c6c38d187918ce00088b08c5f2b8461f462585222fc2309c2930a09031e0638c348c0f197461a46058cb630d2301c65f1869180614486068bff27ac61e45fd93ce30f217cc13105f102562f88c3101290a6600082988bf727a461e45a58006169208ac28702290e3e1c78c3c87230e4461e4395872a30f21c9c3931879032e0658c348187030c61a40c5818a30d22fcc283005d06de0db8c3888831104620444988923102223c447188111162228c4082870a2c0a141b3836630e20cdc19b186d17de14386c486730ce461d45f595c630fa2f9cae5187d177e3a58c368bbb1d1461b45db8e9a30da2ecc747186d175e5738c3e8bab0a4c60e4341868230ea19bc337187516de56e8c3e8ac70a142db431780121442182cc370e1a2d1c3a54047808e158c61b42b1862e0c146fa8df71bda37ac14a82b1060a37d46f586971bd90ac661a80f51bb237746e48db105610c1618285d50bae0c146d882b11b9636cc180853f05660bfc152856b05fa35246328d4a8baf0c146e28dc91b620ac22eacdc31b9236c415845d39fb210947ed45d185d20bc413d45cf87b2297c1de45cd8f560da22e2ce710f1a39ca1f6c3ed187d170e51a8a3b189d16d65988cf3165115ae2b58d5c8a8b151485d45b38a8a42e2182c3051bc50ace1598d888a7f14fc6cb45b1838e1e7461c45af987a230c53a89e48b5b078429d45aba12a425c2528c408b5330f41ec85a7918627b22d1cf87069a3e2229dc28506de14ea2d0cebf10223b022cfcfd914423f6a2cecebf102e3b022cdc35f07a20f022ccc79b03b60a042cbc00504fd165677d888d1df1164e1bb84d8837306e461c4591877e326c1dc4589943a28646274587878e0f8c1e1458582aa092c12045818bde0e6a2bfc49d029611da2bdc9050aa624a22bbc7130e3209f22bac251047507ae0f681eb04f50fae1f483eb0ae317bc340454782aa))) (q (ReplayFast.packedGroup 6 0x334428549518076030a4a7cebf044a3b024a6cc070a090b8616e82e104f5252e3e48bdd174d25262f38a0e928f09342824945829e15d24a1cded0d2e37aa4a0c6af04fa22ec57444b18502232c258493f8d5e187413e493da0ee415482e493b90d2176249cd06911da41aa49bc2a50ac20c6c0dd83270b8a397a49acaad180a2ec2492c3470692313248fc08b011a13ba2a5c56d0a960aaa48dcf7318763e547cb89198b463dec48bcf5d1ec924467c88f930b463d743324907889a1aec2478906921f1ff467087fa921b2d1c3ed47cd8f8a1f34485c24d0a091b0e22c8c408c3b30fc5e088bb09d9002e2b086c312163974444861d0015242e17e800a911321bc72445aba05e2af481845619c1e047c70843078b5630ea152c2a5111230d42b08306902340148018811121329ec61a4907a1aa0af230ec2b1055d17a630e85e90ac52076132881c80af015c02a80c691f7054c46942098aa615ec104892a91f3055447bc49508ed23d627b83e091e7171472548f1892a10fa477c153119d014e02980290bf123b657c8af7050123ae0b08163165523a661a87451049239e13e82a911cb18842bc82aa81eb37b407a8dea91c730fc45f8931046e16da470c3d10789237e61f86d511bb22e427648d98c3a188413e40ff81fe30f246bc2350406283246acc370f120c16386830491a7017446748d1980a2ab45d948cf807217e2466c133027a1a0a087c10f021a1a02464c68702561a02463cc3f05021cbc45f8237126123165ee87f491671a4c34a8c4e8bc71a3c2f1868a85c730f417185cb09dd22c66608032915f1a3c2f1868680a300a402885f8915b125c23b465d8bd21972455cb47084d22a65928b1f174d229e0b088a584ca121a451cc370aba2d1c2bb846c914324ac1048928859f30dc38682ce85330adc14c489f846a080c50742a1987e0a8459f84ec913b00f42fc469b8bde10c2204c40918711a6634d8699189d226e61c87850dca193244cc1d50c991b461a9827e859f30dc3c286d1059e32dc31c48978f0a0a0244acbdd0bde282a0e8ce7103a239ca159cebf10363b0214dc5c51cbe155214ac29b052a0aca449c0470aba030a448c2e105ba2092444c307008e0a92441cf651ef521f673887a31ce521e636882d390d20b4a43bd06915f241aa01ac0c7006a030a437ce71038e39ca223c4470f5a30ea223c3d1187a111c5e08c3e888f0f541ef83d1187a30fc418877706d2197a156cc41055a3264223486b943e17945084861a092417242ec81f050121665c28b8316551f663ec85de90ab39c43cd8e7290933acc421ce971d3d20ae55c882a907f3afc40f8ec0907706640c885fa834f20040d387fa906b00cc0c984ee906330fc556882f91862cfc3c0482b916e18ca414c2ed05ce09ea412c1df03c209ea40ec251028e08f240bcfb11f71205673887931ce5204e791846f1e49204680183df2009201e2f38a11033220023fccc3f155a2cfc36a83ec8d8f1b1c2fb47f797ba17bc2c081a710011fd65d68d0717551fc640487f081ff22f449882350065023e04785cb018503e66f68deb01f203fc13f47f38bee09f23f8c80f189d1fbe7e88fe68fdb050409a864c834b041408081350349052603081488fd704dc09486828fcb0da450847dd87a20eea3edc57716550c1618287d9999e142a3ead04d20c241d23e8c16118710f5e1eb827e8f7704d409f86828f63203414047af84ce31323d6c3bf193a0eea3d4c7070e1609f23d3ce9f1d651e964958ce9125910162f78a11073a1014343478d901a179c400478387a20efa3c0c4ed039a175a3bfc239190a08fa3bec55b12560504285454d8a9a0aaa3bdc6e51016200a3bcc68b198e1a123bbcb3f0eeb230c09dc929027624c2256cc3d06ea0da42e484ac8ee31a3c2f286868ecf30f44618bd109dd1d962ae8b511251102e348840a8ec71c343928575186d1d5627b833c8e97217c3a5474f987a2f442d7474d84fa1c6c155474b8e12214238fc55105551c6e38f871b04f91d262ab865a8e8f178c40a87fc8e8b00e4271473f82361cf609781148e7330f42e08bd10e6f30f446186ac8e6330d42e3868f070d1cbe61f85d70be622fc36a82808e2b17cc11784ec8e2322e4319470f8e2e2142382c1e103be1ac2048c0911869138e61a825509c5052601c81490bf11c0e20b841504f51bb60df81c304fd1b065e08aad1751059601d81650bf11ace30d856287bf0f7c53a8c3c8d630bcc17a827a8d5f2ad455b827c8d5b30f452f84ee8d5730d40658c7101891aa6836853e8d4f411482f46a5a08a4162199d03520120cca350cfdf1fe51a7e1988fce8ce33ed47e7466b9f6a3f22333cf8d1f450bfe17f8f768ccb3d847bb45699ec23df22b2c5690ac916667628ed886ab0d5475745959d363aba2c7ce9b1d690c9e1938e8c85470a8c734458d9c9e39a22b3c2a31cc515567278e628a93151483786b320ad15162a186b320b5150e2a285430d6240da2a2c555208d150e2a183330d5e402a2a1c5030d5a3fd2281c5030d563f82281c3310d523f2a198c3310d4e3eda198c31f0d4a3e9218fc31f0b2a3e3a18fc2ff0ace3de217fc50305fe0c7c1988f2a8a07150c7b142ff8a060bfc3508ef08a0712bc34f8eda895f108c3388ec688470d543358eb086ab0d543338e9c88031e1c3c4840086ab) (q (ReplayFast.packedGroup 6 0x30f41dd83cd14f6082449581410502179c1fc8193032d2b1e54b8894832f065c3024ac587d230ea561c0e5157e30d44ab8ab318792b061e98c4c957f093411d4ab394f60f345598abb91721d924abc957120523f655588fd187a07bc1e68536953b182c54e8c34956b085463a8216956730dc125823a955726ac54d4aa9811209fa553c5770a452a9675f82211d810e4e61e839318ea0e52551c50f041d2a86489891508512a7e12c824b186e153c5a08a9f0555152e30b8c370aee153c48a888d0a962a24202846d168230fa54fc4b5084d2a76126823a95372f0453347db96821f6a365c6cb1d563ada542cc3f178613b2303c9151655063e301818f0c0d29be12681e30489299e5d48ce517611be630d861f05850d0e6ec8db105290c861a186f886030c0419042fd85fa39fa4b4c2af1d011be64b486f8865725a482743298652204c1958f6e90e70ca47b544a586523da219acffd066909762528c3a84b3096461b825d10e630d24a0cbc112811c161268705041d28fe2868a6e92e70054533490381e6240a4a9c0f312e524fe1268825047d20ae49f8c3e8f7b268c51f400996c200223b1c10312a51cfe47f882a8d671c843b142e58f7a17043594145828a1cfa0b2c2e502c9272661a83d107110b1600682c485d30ba4542495f920a257a14fc415053d271e2bc89c68a3741a4835851b13910576208815c8bf717ec61e4a9983ca055c42082388b1b1afc2c64a93922a244c13e4a91968e2282547c8c3167e24a2545cbdd17592a1e3d68c3a8e97186443f87c90e952a16207829895033fec19a4a7d80c217e253cc24f048e3132537c27d05521b9c3da8a4094d30b0c5d34a678e060a62531cb470aba24a252ecaad17822ec252ac88d047129464d18bc7149f1ee44624a4793462f745084a418d9e17da4afc57912bd258e2bc8962947f2f1c4f64a3d849a084a4f6c7b9132d25ee61b8c3f13da25ec38c850c947727b461f4a1587d20f1237bc8c30ec91bd6286851286b71bd437b435786ae0d6c626458386360c9c0dd886f1cb9019e50a859f1879016e03385831871015602a805b042525ae7f1849992d63fdc24c4a3995de41aa515ce71099e39ca037c06900de084a02fc05f00d6084a44bc789112d288644088508b9b39c4739887d0b99285e3e387c504f928567ec83a31fb52826010801f01f2250c61a493d927a1ada2eacbcb0ba90d6e7c3835b1f11240e28688bb0c650d5e7c48f8706ae30ea1adc35b18751a863508332897f240c25f4a05987205844e04a03879a30f2500c5e7103e27e64008cd50ffd27d60a7815304f527b636b8b4109d90bbe1778c3a93d730dc2ae88730bb102de05b827e80c7083c031821493d33aac2d0893b9d663b22447cc370aba24ea07acc351b8a03d23eac6b712d21f52004c88f0011279e1b684e109b11d1661a83d10e8a30d24f2cc3f0da613b231dcc390f0a1b9431d49e396b62d842c449e19192069c20249d38bda1f3c1cd4373936626dc13e42d59d7e3b042ce8821189d0a7e1b9829f05aa0a62385c169001a0b9401d870a93a33b3c7558eb2939b24ac45087ed05011c2e2fc827a85571c2c2a782aa93970acc41f82809393115462649c78e16148a15cc2b9188127164b4904c938312740d840bf811613d205cc0bf0172083a4dccc97072126a62e382809343310424b843e8e7b115c62046ad81160234356415d82ba1cf24cec11f0b6d266e098811493331f244cbcbdd176526562df88bb04f9263644087fa892701942494091931a30fa046c08d0121264e476800304fd26363178cd10bad261661e88bb178200ca47ecab511f906e661c81b718d206e24c1c11b04aa083a47ec8fd0e21237612e820e83f730fc13e86af11b9060609381fb030126061e883710f59076e498813b03b525fe4618b3f12621ddc0edc2350501075e7388e7303ae076c13f45078d1e141a4bec20f0132084a4bdcc370dae2d042ec406780ce30ea4bcc06b00be083215cc2b9187503d614a831301ea37624bbc35f0fb925d6270838c92e71abc388497194de29e462742e3987a2f1c17148b1987a22c42fe42b18ac2397c61c8c371c9621bc1588e671cf51ae618386b88a8b20442d582a5102615842a246f590221bd2199c5ab10220cca354c3070d511ad618386b48a8715842d58811054a204c2a1905e8933204424c46bf8ac21afa2b2c8130ac90c864098320895f158415284af1dbd0ca640983288dbb204c36e42fd8ac20bf24b7c56105610a8e152856105450abe2b082ae86630a94409856106623f2217fc2a50ac2204c17f43558ac20a941aa44238ac20a94211431f854a1584409831f1f45159e15285610acd25b61528561095e3b62193c561054a0c9a18dc561054a0c6a189c561054a0c4a14ac561054a0a52362c00b0d891a7e2b08813054a1a7a380c3070e0112ce18384b28d7b0c1c35e456b860e15aa35bc3070d6d1be62d586f88def16ac37b433590220cd21a1c81120020d0a4b5c5ab207125a62d5903a92cf29e42ea496582b6057c13d49638c161c8c1554961987a09f44ab88b709dd257e30587230e3d25760b3816904f5256e59b8b3d189d254e08285730a1114ce61b85330aae1e244a9447588ea41f24acc8850e4221422fdc5fd19d217ea4abc9af136209f24aac0b504fd18e661b863912a7) (ReplayFast.packedGroup 6 0x3e1c27b8f88958f30ec2518065066d2b16446887f072d2b0e2bb82bb055230dc61c824b0a092ace2518c3a955726fc5d34aa7955a30145554a9d917a28cc2ff49699dd6096477442af92d20abc5028e66855f0abc73f4a059ce239cc72f8c8d1cb9261612e8c4091fb1abc3f948d386da1f723a4c50f17820e4234ec69d0d460a02387c1310dce2812321c5ef13c1186e4468881090d176e2f788c882b30564469458b987e18bc67585f28afb186c30f827c896b30ec03283e9066d07160e281c1189911ce2df856280bf022402f806f00aa02c2234cb3319b62ca2228c1610489112e725858d186e39ec73e886f1cba155221ac3e9105212a2209c24b104a08ea208c8810c1a1a1a1dac88d10010c4660388810c1a1c3a0a0cc0705762204089c60d10a1009661f907d022600944898413028226fc2648b2314ce07cc2388bc1187a328444a8a9707790be624c82778b3e3f8a0e7c24d0475009683e8c41187e1044012811301ca05044df84c90f92079467287cb08e211a423984130bb607bc15c8c3b157e30d4243823b111a09641258c371682073c3e481e50476092c61b8b4104b2121c4468abf186a232c0f789bf19ca1c3429b85330502179c13b8c0517e62e045ff87490aba114213bcc3716820ae44df8a67084e2f0461e835f1942157425a8643086a23f419b41cf98720ed445385ef039e17bc3e481e520fa30fc239823b049630dc5a08259090e223408981ef01ca05044df8ce50f9611c42098b81164a2794048874913ee1a6c02d857d04ee12c20e7ca67178230f41af8ca1095201842fc855d0c862a5c2308a11039e041c0808276839f0c4449684f70896073c20f427785ee06642c5841f04ee0be22becc370aae15f2228c6390f0e1e2c22847499162284454b84a888a3289422845db828226fc0898c3f01ca254a1dac9470c1e30d2012cc410f92079483e84730476093461a907d187e1f2423981e508e2050454e80250476092c61b8b41049a121c4468259022607bc1da89bf0826190c53d8ca1187a26145e0820513ca141c3a48aa68a6f30dc3c286d30bb5009683e8c3f08222a7415c811303de0ed40a084c90f920794238846908e6104c11d8259049a092c24388a7186a30dc4468c3916821c34299889b154e23f41de8c05155614dc61e835f18760cdc012802e954f26fc53d8ca1153f07bc61e8985178208144d484ee953b05044df811301ca254c61f46438c3a1a6a1dad07d028226fc1da81130f9207943e5847108e630fc56188950c3b2a242afca9707790ed683e84730f92079455f8c350c3a30dc089841303de0ed45c08b05154e2a5c47e8487111a17bc465877111922a7a1dac141137e132483e84710826299c1da855f11fa12a454e8c3c8abf41f42098141137e1324533811303de016c23987c903ca2afc61a861d186e11c43218a97090e08ec620888d04b217bc4658771082223241408c3f0da62d045e085f5187a11942af835e954f0ae402d907d08e211a419b4a9f93ca0a0254ecbc1187d23f61f48c3a8abf157c2fc46438572016c83e847108d20cda1dac2b900b6050483e847108d20ed419b461da0fa11cc3e481e5049608ea089c7c903ca41f42398113186e092c11d461790f61a4c34542098116083a089c11320fa11c42488c3f0f9241f423981e50476093461a824b04b2121c089842919ca1f3c238841304121f2483e847303ca08ec12582590852093461a854f0f9e15dc5a0846d0c72044c0a084c919ca11c45e0893509520ef453d861703ca2a7230bc65b031e04f414083690a95082661e82090951152e46088b0822710a414181410f92079467287cf20fa11cc54b84870476223412c824d049630dc61a85770a9e31042088c3f168218e44df846d0a962a5c089869b07d230ea2a5c35f187a196c09e8ac50809050661f907d08e61f240f28abf186a1f2c23884130a9610a42108c41081a08ec1258c371682185c3e4907d08e607940a0854b085208ec1258c3716820964243888d1876232c0f981ef0f96108455f8c3508262a5c1f485ef0c3a1f2c2a58421152e33940a0842918760fa42f78a110f9241f42398c41090e22340f28abf186a1a6c11d824b186e2d0412c840d119607cc0f787cf08e2104c30783bb14f62acc61e882b1782287c3698a6709de0a0459286290af9187634385070da6279430e85f5170230f42328ab30c86296c3d6461787720f1460288fc8afb04cc31c454ba0fa11cc3e481e5153a039430b854b152e15f24c5c0e5154d15f630b85ef02820ae483e84730f92079455f8c3519ca11c423484870476223412c824b0d3622bc08788c9186e045c092857d16820c342368281080a262c10089a3136a24b41ac8c3c8c2f2a7c1f48c3a82832b1c214907d08e61f240f28abf186a11c40a0854b0772185c54f414182822b1e83e847108e626ec5638a9711292b1e3e481e50f960ee41e28aa11585152e214907d08e61f240f28abf186a33943e78471090e08ec1dc849104b2092c2a54a9fa0fa11cc3e481e5157e30d423884130476229c1dc8c39180a2a8454f4209980a2a8430b854b153e229c61c41978afa0cea0a0c4290f9241f42398141024e049461d83eb111a121a0a0d07d08e611c454b84290f92079455f8c350f9e08ec12c824b186e2d042bb854f0a1611b456389a3136a)))) (q (q (ReplayFast.packedGroup 6 0xc062578300986730fc59f88c309d930c64978cf3124d30be08b827c985b0f441af87ac978b2a245e248118bca1802284c50710221422615c1bb0b1d30a616b84fe984f2fcc5de8bb0897330144808a89097130962b986828d77298430786ba96df14845a1c5eb09050ac61588b6a8897112c5b54b2f9f262dba436cb3f0e4e1ca45828b2e903b2fcc5a1886d12cd0b86170889c86870d0c189881d1b852ff66f68deb17fa03e2611c265048930861458ad68337066c5e88c3e983f001434e419b8336047c27642ff8a7a0bfa60ec9f50475306e195906098330b5c61d4c179ef63002559cc07130a2ab42da872115652cbe2868b2e982b0bb447d4c139dc20c52608d0690d8641aa559cab3187103d607a8554981f0aec2868b30981b39ec5b54b29965a340c5944a9b955a2a6a601c5011ce530067c88b6e97fb0a2c34e4bfb8aaa06ea599c047008a24a2597cb2f19be2cca108c21118fa084a5fbc1bb1d412d160dd85948b671ad4247c5b3091d199e5a2866697eb3d9c7bd4bf189323d947f18f7b17df3f345f6cf9116de3ee21a9cf8706a63e22488c91116dd24de5e0893697d7230c5814be9902600144e54b659d423aac4f48eb316c92f9e7e6896a97cb2f045d94be39dba0c025edcdc3186a37644a1835496e7092c0f18b7297af15644954bd384962bba5e7c8c3178220d25e6d06911da41aa5e5c7850da6177a5e4c03b0bf12f1652f890114b5064e1ea8b3f17a21d3c2d485c1160a064a172c5eb05c90bfe17f831f0cce2ee62d18f5c974b19943334205840a08040194ba18f6a1edc13e4b9f943e17ea5cacc41092a30ea32ec4290cb92e165db87f48cb7155c348865a86231f2418845f78dce17da29bcc370e1a2d0429b4b7d952e2a241dc4b7984be091c1204949918613523e3ca1f129111ce3e3847296ef30dc3c485570a15274672e89d118712dd60f287c9049608ea4eaca7b14c20eea38ec71d0dce2752239c5ed08e52dce132824493a3159c4e84b7186d2171c2784b6794f629841de4b538b962d9a5a6ca73118624a24e8c1bb11e60cca488cf7318763d9c7bd891092d316fc32e4937918613ba41dc54b13511e4e3c9879b0501204e75f82251d811d8e28387630ae62046663868a8d772a4c08dca8914b5045608d8114825704ac09e86568c0b0a24140436186c220ec14045ab85fe199a2c1c12b0c090926124825f048115863db865c8a93092412f823c8a071aec24740f59b6203d2199cb4d1b62160a152c9d11b622d344b4833310260a942b085031fe515165a68db1126d14fe5a68db113a225a42a2430793a22d346d88969060e15842d5881110260a942a4853e8a8727445a68db112d2150a333c9d10ccd12be6d88b4d095d1ba64e886e88943274425042a39b620a8a198c9d11b622d344b4833085ff36c45a682fe86ab36c45a68354884736c45a684228acf36c42b3496d9b622d344b643279b622d34193431b9b620c6a14acdb1052906ee5a681ba8d8b2d34362400b969a002c74a8ea88d3f27445a68db112d21a7a226cb530899123e5a9848e96df27447d34b6d969a3a4a5b5cb4d1d212da64e88fa896cf29cc3b347b187d20ee201ec80b0f6100be01e802e8c33302c30c8850863f2d344e88db11ee60c7a483cb530d7a241a476c6c3051223b2571cc390ae61e6c5714b659d963a5c2ca4ad996be2b625b1cb410e2e2caa5afcbc1011630f25aecb4d1b62159c0dd8889064d15b610e8c4c8a9b15b42a64b5996822bea5abcb3f155a2caa05bc06d009e02da5aac55b05012c064618b0096a742f45f090be93a33e744e88f9d134e3e7a4e8cc3d06e23e7a249ceb913a10e1e2498c3a86cf0e1c65a83668887110c09f8cf3125d0896112822104fd0536392814d18712d3674381e51d112d2e1ea83ba872b41747f183948fab3f9c3ea4b49938a4182253cb47094d2d1633285998b32159259ec3e9077918ce1f483c086e709f41b9863296770df41dc4a03937e26d44d18a0307812ce661d849d05d60cda1e1ca6514f60f0a59bcdb11bb2250c18d43139b620c4c07a4b19894a3dfa588cc3d14e6172c26a47d595021f52584c8471da92c1647f890504f92c0e61f8b3f0bad086e1a8821b12490c4e4a1831287f32a5c2f783f8960330f452f803295fb023404585fc95f72cc467b8b2e932b30f4458899509e120de4468837090d20b612c882d04752be608f84ec87970f8c1e583bc95830f245604af386023b2476e4aef83c608ea1cac499209101a61c6806907290c064b483008acb25a42b2431592d20c5236dc9690db50b2e4b482ca85ff25a417f431f92d20c7a574cbb511652b9e3078a6514b52b962878bb095c71c84442865695c32fcc5ff88b28cc71b9c3314adf8b161c540ec8280932f26d44cb4add80b615e40d8491b9f02246a520cc09136a2e9a4edc60d10b621424eacab11481210e76689d10b42210a0c9c19313b627540ed4ad98a1e2f0c10746c38e7a1b0c13f47ab9ce21eac73949938d86264a4eec9dd13b616da56bcf871f120a5c36849a9935230f256ac0050501264e39e899295a702140664087810e1122568c88d048126a64d483748a9730f450d854a91e323c4620470781c203c438386cd0dce23f2567cc3b06a21182566c7250e1a08ec1258c368f872ce45ad8b348f831f043e1827c9593) (q (ReplayFast.packedGroup 6 0x399c6068b6499b315745a8875099af0f4450a4cd596822caa635c8810fed27be53989ee921329d41e88c628c5f072431745e18bc2158a39ccc3d135a1ce21ecc3d91211075e0c88183076907465448c6a839739c473981d7186e171461c81d1039533463e48ba6897329944da84b8999f07844a34ccd83ca251a180c36d155506ee18986bf1cce30342aa81bb16ca3a5c75583009993120447c4cc797c217bc65d4cc5952e0fa43b84903960a240c13e4989954a03e23f2c1a70fc91fc63f889890591330e5a88c74998303b4077835d056a0ce2573c4bf15cd1b462ae850a86bb0d74368411b933e046a059c33b01660cda65fc2b9066d088e446822299330ddc64c429389ce0a4a65ecc3504aa21b25a7c4a10dd517565a785d484330d141a582189977232420249e982b209ea3d7c87d0f560a0210fc25f0f5d086610f821886a70ae427c4297980227a41a982971026166265cc7890bbd32de4618bc118ea076c2a986af13c91bde53986f6996314dc41d4caf942e2632224c2b9089132b63448ccd0d05319e5e08c668227217c0894ab7987e2d443668ab707d92a2e3e48a8a9957058423b41cb839609fa22acc3f16822ab4276444f88aa113c6264bef89322fbc7f14c1f88b22e5204dc09b04191da654b83e913c112b62568369183d088e09887690361087e111821f04fd05160f3814499530a6c4448c0c994f143c0484a39947241a2650cca1187d32961f383bc99471fac46685de99431b4c2db8c9f835207643fe4c9b80b60194340493b9d3e24ec5f1429b8b1a303414d8a9e99330fa41dc4c978aba2d1c5828928992b301c4d18c3f17822ab44cc4c93955a2662648cec9062923f640d8ad5044907f60fe8c3b09463102371c6e30d9223f2646cc350ab21a443014c89808a0f540624c878bde2002642c06f04fd320612c860298ff0bbc22d4b1199f22c4263ecf950dd131ee6e18c351bb22f6c4a18c798b3216842b24c778aca0d542d085989533099454c4c75918624a2639c8c3126531c641f894f18052e5656b828915910976446877e83fb268c620825d03fa30fa12ecb95187230dc12e8c3e98d717bc508425d84ba2ab45e088c50f9e1f2c28f872516e926a663589a88ec71d8c1404c1798763dcc2d18c168a3f2c1428f479986d21e642c44c6f952e291a14cc2e7053131ae45e88b098d32f0461f41cf904a073a633c6af14cd0c964e5800310250af619282bc978b302c3118bc4984707ac6114c6580ce1a823bdc87f0f661dea5cfcbd1173d07f662081fd092a30ea5cfc5c9173d318e41a81db0065318650f85bb0bf5317e081876286cf141c1b342b3856614f262ec8731efd30866108ac88ef71b94405877a8fe7055454e471b8e361fca5e9ccc9100927be2e38a1f13dd27a67b98c3b1ece2cb47bd8f5d0b463002367c6cf09d90c6618c832e8b7f16fc277477b900a33243bd41d583aa16da4a9c9e917c51e464af827c8f1f1e3c3c88c4e83fb07f46208ab283fb078c61b8bd30aea053459f81fd130a310422d82510a0a30e43bf888d165215d4177890511fe30ec4a989f5050a09f43738b9d0b012f4e0f18c35186e31044c281fd180a2f4c62e824b167e08ec0a6845a98bb30ec2518c39110e23fc4828b2105de092c2f7823b16520ee44a98a9713ea10c4142857304fa1b9c5ce88fd148e1b241b44bd383c62cfc1258bd3029a2ca41ee845a98b70b5c50a43ff91960a0204ec3f1013a0ffa611c251028e308a62cc2950aa9315e7ca8b6a98ab3f143354b2986f20dec60e46b5a096417483b86b709660c6435a832e83fb31040fe8ab290db01141ea80c283fb30dc620898503fa2a740a685b516522af455882ef160a30ec142829913e91976270808b042507f66208c37186a07f461d81e310da053432e486d83c626142da8b29157a2ac41778299160a0a144fa865c83fb26140fe847310d9314e3d989da96e7051c5b94c51a096417483b86b709660c9415e86b5891e1ad4839903f0d49312e7ae8b2c85f319c417c474f81960314355808d0e9d31267e98fe6965b15a45978f730cc9159674b8eab0ac907f659f85b5165a07f44828473181d307e66185fe8437143c4584219843608644924611811a13c22b6c107020226a2239c61108e5150675f8ec10a8215b2601cc031ce10e561ca9070932741a44c9906a91a32f744684bcf9ce21e4c7394997980a2a844cb4bcb8ae6195a32ec24b04750a661bc829881e703cc06f865c92af039407b89568623217c1884a9d83c62afa385cc3d14d62a72383c0f70f961c1a36dc011001e1c2a194c6db06510b2e16583288dbb1b6c36e4b6985961b72192c44d06490c6622683188dd32da43744b6d96d23efa5b5cb691f790bf617e8b6c855f0abc5b643159dc60c5254fce7d16d507de0fb8a9e91cf2a4c4734937926e30f232dc65b18692d4e5e58c3693172f3c61e497381be262a481c0e51205254e00889728f6b03944a9471d8f6a1c722b0c5bd0ac126be5a98c3c905b0794416436786ce30d2221c13708851cfe4d7873e8243047c09042f780b60bda17dc2b905f500be0a9802e8fab3f443ea40f99bda37ac60f80f8988f047c6194a7786da0f443d6498d8bde26324b6cfe71f8a3f422eaca770ba915964b68564988b0b5c1ea8b3c98873f147e64763820a1d8a257c36d05a1) (ReplayFast.packedGroup 6 0x1bcc7f3835b15021bec4e2906120ea1af418c85030ad641c482e904909323f8c7e68fb9165a31ec2098e4b031217e2068d07d1882125c09889b50096017c15c89a3187a26fc4d0844501a230ec175858709f623e20b5cc390dce09f44af80dba0fa26d402589a3187a26fc61a83d10fba0bcc47440d982aa2dd2026cc3b05d60772025c9a3187a26d41138c35137e41f44c087dd05ea0bcc0b583590f060f4461b804b134630f44da8227186a26fc83e87dd05ea0bcc0b580db0f05012e4e4824d0116209405d8893018600d4122804b01b201341d383f081b730d44e4824d104a036c1224227986e0c4402f8c37168e15744de89bb137e26d44d18c3d13fe281c61f8227160a41f41ac82230aee09f415c8cff04621b4c117805f137a26ec4df89b5134630f44ff8a07187e089c13e907d114e257c61c422f8a42257c11785071872323c343816114a908c661b8577160a09f45a389eb045f2d1c83e852112be148c61d8c3900b60bac0b0850508c22ce422f861b03ca069c6628c82844f30dc2ae8b470aee41f407087070d9a30e41d583b102c2229c1ac861b0862328c21b848505f60bdc27988da84470804101892c83bb127425a41d38f962234132839b0dce30e20e6c9bd13761b8c210416b88ea1f72088c06d12a9017e088805f02d6223461c8421137610a43738580837f0bac3d8416b80be30e40888421137610a42f786e702d6121c43f839a82d741f40aa8c370e0e30fa02fd07d00be0bac61d405f822210844dd842900be1b9c111405f934630f44df89b520fa1f746e183130d7e0abc0058ca91d4a1b2c72f8c3502c2310424b89bd02220b0c21089bb08523ec467f835909520eec7ae8a97079e0f641e3822f111a099c132825f0d36376475585810fee016c2f789431d6e04c40d0819d076a2d7442181b716ca1b7418a84a502d60ed4132888d180e1044118823313b60ec428381bf03860014676822500be09fa0b5ced517c63d9448d8f8116d61b7c25081cd137604442148cff04ca17bc1da8421111a16040ce81310fee268c61e89bf136a1f7461a825f04ce26f41618c411fde3ec40df81c5187605ac61f8b3f207e415428d888d152e41f41fc8b951f8a06641d08fd105023f643798fe70ab21eec1ad8a811ee624ac37d89c51ef62c8c8308c0120ea3ee47e68fe30932412482e90710ad6241c8548b89081a13a42f9844f0559073661b83ab168e07744348ca3057e074c6268291044e073454b8199141907364118827039908be83e8a97186a058421484870c1a220461d85ef19361c3c2c04223910e16020ebccb5125907361fa82f682d730fc59f88bf0bea094c1fc412580b61a6a088c9b5137e0444092907d05d630ea092c7b11875044683e811105d630ea088c491137603844d18c3d137e26d483e87dd186a14842f78cff152e044458b8aff162a0fe409285510e3e257c2a681cd044641f44d18c3d137e26d43ee8c35137603842908111162e2c544de895f1872058438f855102d6075c5ba87f682d741f458b8b1520fa30f43ee80e1186a14842a8871f12be30dc188816b18721fdc45181e504b21412111c2810ee2075e440816a839b235c105892c82d730e40b08c35111a19b411e845f190104961ac907c822330ec0928a97137603844d18c3d137e26d483e87dd186a14842f78283188226f467f8b27160e2c7c592816b0aee0aec08b8111187630dc30b83eb0d120fe4446888b187e0d640e6825304ea141c57688b312e22eec4b3892904b211bc12182e9104907364df822f08de0ba41e14125952e268c61e89bf136a1f7461a83f9024a310483e89bb01c2268c61e89bf136a1f7461a85210bde33fc1ac89050aa21c7c4af8c39187e2ab459f8b35180e2e645bf81cd186a15444dd80e10a4217bc67f89bf111a088c34381a703ae141c105822e839b41f461f8b3f00b624140aa849505062b741e1813105d20adc3ff846f054211840cc85d7125a073427b4125986e0c4420589a3137e33fc4da8c3d0fba26ec0708c350a4217bc446869b115e23240928c37168e30fc5568b3517322dfc0d383fb07ed102e482854f20fa258c61c8161090d0f0e4128584845f175c2fa892d170e08d4283840b03461ffa111c88d0735075e61a85510262058407082eb093a14842a6871f00b62b7411181d7045e08dc129892f07f20f0a0ebcc350a0e0a0466281d7078613f2641c28109ee2f5a5e2c99f178906ce64181b299e30f443194b63955a2d8a654cca9089533be60489b513cb2a2c682894a837b09ec4b2806103790fde4f283f70bad33b628784e1175d33ae080810309ed2fee59f8512945f397461c8c371c9217145fd4087810e10fa104c24d09c2078c1044a0f83c613844be435394220d4c5074a27944e28bc62742b398ee0acc2cc45e98f9e17a2198cc3b092a0adc19b42a586621a841528ce98b3e3ec2354c6a50d51336e66d8be2960330f452f8c3f17822d44580898b196d339e7f2849888570e74215418f831e225a542c255041129f636b8a8493d317444f447f197861abc5d9448d967e1232164c7f1130e0b221d4c27b075226e64b28a7c871f30f44dc838e99531afc61c8e5f1cce32a2672ce9f1d72210a5acc15716b1338e17789010951338654b8a89077d337e07086e297d72fac61f4cdd85de2d5a66dc3130d7e))) (q (ReplayFast.packedGroup 6 0x313a1c2c3850706083a398cc35187e29cc4618731191a1e0414047938216041c3c981c718710a3614680d0882f210c7ec4145882e051236fc6df1ee63dfa2aac3130aa9236e5f088da9373399c606486d90da30fa4d4c91512e5268604582130cba2b922fecc3d006629d42fe40bf811a02fa4cec15516e9259e6038cd0916b1574548410f81ca221c4738a89021d0dce46588b506e524c63c485a4925f3adc76646d1968e1b42495c90117f515c6443857092472f0441841fd83fa0cda490ce711ce61e5c3ce8c4e8beb17d461f46058f56181248dcc0716c520f672f8c39186e392c41e490b8f922eba484c50f16be0e32483cc3f17822faa2fac11f133a34142fa48fd8b8a30da474cc3b056e2b1a46dc131131920464088c3691a3301c64948b38bde2a241ce48af910217bc0d3412f987204bc25181b0902f167c40b45518aa22d323d1c1c70f4630da450c8bf05011a162e38684842f084c10b850f188d223e58282a090e330ec7b98ad70dc11a5634a8a830d0d21b62eb8cd30be9210e5138fda907b21bc0dd43af94e60eba413cb510dae223a2ecc92312421762411c4a3188120462ae85d88d0b1a3c50f881088232a5c2f7841086bb11bc2eb42b5987609fc1ae82b509f106160c28685027e0a02401c90116ad1ea63d485f68d871b0c58141879006061c3fd4805900a2e4c3fe481d825630923eccbc30dae2ab4619477d87a2224a3a6c825157d1c7e2a98cc28e1f04140808c37112e156c28542f3986e2d5417947059346260461e46f385de240427f8c3a807700ec23046e38bde2a2444086230d0d181643e86050395189e0f1890a8c2b1f2451045f385ae32920aecaad02b90bce61b870d112e1f62162c5d3000603420ffc88d10fe08f2088cc3f17ba0b1430a862703fe21144278aad186a0f441fc83010a2a04443ee42c583fe015c61c8845107a213c61f89e508421b9c2c041ff8c1a30ec61a862314ed05ae0458a0e82bb2f0c1fc4057987e015c61e8845109e161205dc2df1955020616f8b4a80af30fc04080bb0c460b145f08c3f010231041b885f309d62cfc371860d186a09443ee82f305ea07ac61180570d620a1c0ae857d023e22e40ff84ec8177188c0b5860d18820dc461a87dd05e60bd40f580ba82d72f742f9816b0c1a30d2371ca770c1a30d22f9c845109e2ab45d742c5858a02040b58c3e858b183461a416b939e294c1b883d10fba1834088c2510a1e2f0c5af87490e0a031c01a8111071902ee20689e6813b2d442f94081813a0204311836d188210340aa82510fba29dc17982f5184607ac122860d04ce051402b816a813b183461a4081987e213c4f2405786f607b461a83d1058a02043c18057018e025405d809c8d77297c63a4689987e1b5c5a087148bfb17f4458808d01851a062148bdd13c119b64fa85748c8f30fc046808b16be2bf427e83f68c2f22342f786808bab07942ea45f394fa30fa2f4c24d104a090a2f0c49918aa3f92087c5ef021d17562658ba68a4b0bac29245b98116083c56c84e1176114d655685348b0b2f742b6c9a3155a2f921c7c589144e0e3a2a7c1310ff51516539855d16a231ca058c697016114961b68cd683af075c498422f862608ba199c545066630da291c199031a1ff227ecc3d0202041c1b489a30bf913de3078a89090513ce13e85790e990bf617e8e71055e25bc7258e49191639ca0b6c15702d912d61ea8908895b32dc61f4193832630f2242ccc1187511d661e8a73135111ce2568c3c88e3267c35d41418f920502230c01113710c9e1938cda88bf1df461b4297852e30ea227c9b511a1112e1758cdc8863322461a442f90da30d220acc611879103e5cf8c3c8817220462943fb821215b21fccbaf19fe2ea21fac9c30bd10f5e5e98802878f2a5c65f414985da05221e1c8710ba90eae40f88fc82b30bc40ac43a7977e207214cc41505310e6e4d2847285cb269417240d181a23f6214dc29b0895007600e801903950d06011801f03950cfe3868524866b011c06142fb8a1e2f0c5af898285ef2d1c386845a85432ab45fd42938b721782148c24f052509de13b8334851b0a2c2e9427597762ba2118c6d3057d08be4e88a2e844f30ec19f8c6d06810776038820e837f096442f823e8343288c541828c83130b1c2d2416b8d62234a088c11d0221036e61f8aad19d903660d08c2e81a33f6c03383d680970bac61d40378096092c01b405f986a09f458285210aa222842838602806f30fc06880d900be41f415c80371872013206cc9bd1376034483e89bf134630f44da83590096036461f8b3f00be281c4ff8c3b130230d463584110282191c32084850a0d00de4de89bb057641f44df89a3187a26d41ac8b3f0096036402f8a0713fe30ec4c081bf0f5a30d4217841107b205044af85730d1e19040e6803681a341f4025815501b2017c50389bd137608ec11e888d073605ac02f8a0720fa012c06c8155047a22341cd823b13fe099413380db08621db481f907d1882125c82a89bf134630f44da83591eba3b54025834319523aac35f82af1d4a3adc4218c13094a002c3658b691cbe37640aa854910de017c50380d9073604c44f98fdb1f8a27fc7f78fb10862250c02d81b701a211c4206840f0fba0eec8548dc3079e0f1c5ae851b16ca2f8c7b2891b1f022dac36f8fd10942) (q (ReplayFast.packedGroup 6 0x3dcc7bd4339861a327419c49e993ee255a4d8ccd5187d09160aa824b048916fe61e89b10b7d276e2118ba480a705a402948f397ee23cc2c64811986e2d4440849cf986a0f4427142699876005c00a882904d10c4e1898c0d153e28142aa49af84ca08e20bfc17f18711df6045877c935330ac46e87a8930712641628fe292ab0e4401a895492d325bc39e86bf1c9237646e182550581258e6ec89430acd25866068889052925461778901078125265a288890b2924de4c2849d16611e6650e878f0f3124565448c9a9213082c11a892c91d3304c0be48e78b86225a312c625145a28a414048e58aaa2d1246eceab168922867598c90852b0a546068a9f140a3162439c73d1cce2a7c4e88e4b18b120364068c3c905b154c28644ff8b1a2fdc72585c509fe3922406c8c317a22c444d742cb8d8a0b2a151c73d054520067cb8b6a8ff73e5c5b646e99f2e1ba236fc8730dbd1f864398f80894b129436f43159d960c523d4cecb17c50bf617e8ea280170bf400542af855e3a8a3c9c2af1d49163e157800a86670ccc2c74595866616522c6c3331d410c4e189858c8d7f0c4c35f4295852a16320c9c3d103250dce1b9827c89e715f427947918f96337a3a5cc090e9519ee480867a8c27184c61e41ed83da0912079c2eb01e513d60f184f4883b228461c415185ae107208ac15102291c165e0890888230fa42084617936a1c1204ec09d187d0b6e132861680770b6c01d42c393620b0a2eacabd0ba91d0e34b80cc8e83301c37c861485971b2c4e782ca8e7b0a5435f473b9d5616844974735901a1a12399c3111b891cb6210894a8e5703bc06646a995262cd220cc24b08311a36128842e8847108c63c43df986a0f7c06345838252160a33fc3d505be0ef233ecaa5058919ee1778cf1187505665428255023a09fc07781588a87022c4c1418383060644400453f8a8614fc83946658d52123a32ac11f011a1f8446e4649992a30f2309cbd1129112ae4d18bdd095517de2f78a89141517462bc88850ef116c6834906b15ee1cf47388e73003a18145e68c370f3613fe4378c3889eb079446241c58f02318a0dccc39038a052c0dc42d1802600341af82d0893f138423bc40d09b111865978f730cc910761ea8a1487df0fbc18bc49f062d0fd62cc83db803a1eac5f442e3987a268c17143b7910e1b9c2c043ad800225721a1c9bd13c90cc6544857085871f3c4b442bf98720994243425789ce095c1e78612850f0b7c23b423d986a022c1ed824d12a1045620e811483a72f742148ba683670bac27f41b1986e2d0415f417f836606c20becf7318761b7c3708bb9094903ce1778bfa81d73f344888fb8817b02f4725817f13a21afc1898dc30ca20a546ec80f310be30e472487430e761cb43a083f501d608f40aa817d180a074a11ec1e10ae903ae61c87430e761cb43a080eb13ea0004143842911ce0b0c3d440eb987230ec12c8575105a08f40ef80e901d605f42e889e9066231020e9c28705862a84289417d980a0a1c0be417f817a392c42f8e49053602f47258e4901e61cd47398c0d1286376414a86bf195217bc6ec84f7054619246e1417d85862cac2fb8a9281e702f47258e490e6a39cc6068943076e30ec05e8e4b10be392412c829b13a21afc1898dc3182a03cc173893f104a104c4fa80e301ba05fc03f807b075a0332079cc3b017a392c724885f10d20a6c4e886bf0626370c3288c3907d2096427f84a914f630f40798c3b07d202f4725885f095230f40f287b1137e25a472483130686370c61c8c15110e209400085810dce1e42079c575047e05f44af80b90a1e03cc2f781d312c10ede6ec82950d7e32a44e882a31b86192431a8147110e2dd427a87788537051c45240f3936203ca0acc03f019902f614d83131b86056405e89a3187a260461d42b197ba321a13ccaad187d02f613c829b052a376412c80bd18720ac442f8505114a07844b2436187aa0b5c59e40bd84f2056414d82951bb20c4c6e186590ca225bc12c836104f2056414d82951bb20c4c6e1896f017a30ea1b0c361180e1acc32c865118760fa461f844b095224da1b0c505047e27440718c370cda16b449b8c3e817b0fa40ef81e1104a20a460a83bd186e02f423089d084f3005c008815905360c4c6e186590ca209e461f8977126d0b060a383b684f30b9c61d427197aa2e12134cc3b07d223a20f4c0ed15a5056614d82951bb20c4c6e186550c6a196432883f5180a05641618283122a258c61c82b110be09944d4893f0cfa30ec17389f314b505660ac8c0505360c4c6e186510c6a196414a8dd912de09644da868d1cce30347388e7303d2240452d8a8d0cf629fc33f872b186e0ac43c985b110aa144c13c8269189e09c43ab8753058109c63fd890f083e07941388821176219741b0472b8e661cac595468d8c6a192432c8e5f1cba221c54485ef14b61a3455084f58eda1602143c723122a23920accc0505360c4c6e1865107ea0a546ec89db186e30ec17583e902b227cc27a88e106be0a1c54482eb15ce12a227ac65109ea30fa4f9c9bf1356335c61e49db85360a546ec896f10be229c4e8cc391cba17144dc49cf99ca304a018cb3f117200c20c7c18f0a15270e1258c1c93830f643d648a182962702431cbc1187d215e61f8adf039222842eb422f845e1652421c85710c6) (ReplayFast.packedGroup 6 0xc7c56a828b154a0bfa29ecf650a7924ce76a88011d563aca29ecf731ef614f227cc24f12490cf64af82c304fa22dc5d482b9160a29cc4438b470aba0bdc64b8933130a0b5c1a684f9067a1a6a514c7cb076d0c7e74b8ba5004221d45148813063d2e7e38688670f0e1b42400cc571002008443a881315e5239672e88e5187126b66e18b9f186914f674b8dc3186a300414b8ad5045e14f450489ac863f282418f49639b86258c61a49db839630844ed491798fa289c2d189169753257c39f827c96e32dc41404b9f9bb2250c1174b9991ba0c52472cc371c9217144724b93912e2d8a2edcc1b0bb52e365568b30970f199418c447586d211d249ed0490de22d3424c8319127a11325c2c42911892046366881096db412c3789055169a31425b5ce970b6224e45a2883f0b312d964b58b648cfb19f44b54b65a07e1c0682486f1169a260c380479f8ba61e7c5b1c6d303612d76563849e96ab0f3416883bb06d6270a598cb410e1a2cc25a6d0550dfd176e82a85da8937123c838849a8a8f092c2a34b3985be12ba574c6cb1f621ecc4ba8fb90fde300443a828c941b008c33e47b39f8a1b2c7e686d912e91bf67558eb315e631c44d446b58d7e283222ac7b9136a2f743fa403d95d2294401e42bda0ba0af483b86fc807b2ba43dc803d02ba30fa01ecc3d18761ecc01e8147180a15d40a481df18590ed6673904920ba41dc24782bd089a15ac83886a518ca30420f8c047169900f63dc8c3f15d22f0c01e8aad07f100f601e89a3167100f66028c3d07a22ce44df83bf152e30fc5e18c370dae11540f88b8d0f661ad46668b41155a1c544de8577114a121c2f7888d007a0ed259ccae9187e2f0c5274b35955a335224dc56b089a0c6210fc21f093500265ec800895bf26f44dd890d960a24323eac35b1f721bec600849910ea040415e828d0fa91ad635a8c0502c605844018c3e8fb3126456f46b5986e057c0ad8c3f0fb230f46168c3a8bb71bfc35a453f9512176a005c53f00152cbe5d28670964f0b34140488991120c4a35bd07d0d6d25ee83a856a905b30fc5e888c3105900f6651803c872b2f341468394905b30dc51d882d12f52bb60d487fe93632af44d847db95261f6a574c7b30c4d260e82a8c4120ea41dc834906b10ee417422c89828f671ecc61f46c59f8a1b1256fc6fd05792a7e3778c4912e9222644489b885470a5444482a28e03126438047d58faa1132522c44d06311b163658fcd06b61b1437d8a8109322d2415e90750df927163f7897586b62a0437d8b49093241d4380c3190dfb1adc22646a58d4a41ca195c32b0df91bc619590628db33f4c7f446cb9fa21bc2362cfd11fd1163e2c786d88d7b1b1436c45638b1e1b2a281c6c50d9512668548700891f42a435e444da152140a197c08d0ac50c1e1ec8a45077d002e18382fd12de399c2aa8a9f1d3e124c6098b1918ae3f447f38a81138a41847598af31eca3dec6008fb91f9a3f8c24c904920ba41dc2b5848f00161b2c36e84a509421bac1ad86ff09660cbc22690d48b93172461e42e1801a0b823ccca190f311e46009897686671ee4576410f90d22b7a070c9751879037e06f80e1021d03de07b879080a70bc402942578b1a0cca0f3c47f04ad04560f381148077003401d49a595d230ea2c6c3130b191b463688c368efb09343be42a385463032463c781118d1ece3d989a4960f128437747b3960e1ecc5764b0798761efc53b8c3c9473040460047a18bde32b238fc3d907aa1c7a3cfc5d30f3e1e824d3cc4b1f71243e44686868b93287c2e4840f0c26269c4e0413f827e1fac3d243ef89d609b41f741b5836e06d4098888d121d2816080828c91433aac2d088a08e7328142cc42a7987e1ce461e88c317a2297c59f850d054e0712429c87d0f56214a26fcaaf09bd27ce4f987fa890328e42408c4e80473b0440d8ebe8043008c0108a28820304040818ac895ab04240858ac890eb006400d8a288b8330f41b485c08f7f1efc583485395aa072a2b4cf5d189615a43fd40f9868203e2404c5d312d504d64298875101218f2094c135025126966038aad0f7917062e089a50bf50a1e0a5828688e3302c2384a07986e392443e8a06962f016c098876d036d299653289c0962311847dc49619cce2582583cc0702b90d4609a8bd680d301a41a84529807a14a257ad06920d628e457a89708aff0bac2bf45298a520a02581cc010ff51e863d085d295db2f0c2274ae998ba2002572c87d0a791b3e7b286ce93ff2fdc61547a18f42105a4d6c28b14511b3e3f089fe854f30fc5e889ad054e14343674adf8dae3362288c8730a212b764d18bb290933aac3dc88488a23397461c8dd9186a370c4a185670a212b5e1b683cd18b5260e4c190489003315c48c880095a73a5c4d448d58ab62352563c4eb09d23132548cc17189525d60458974951f2c145474a8d8e4e2caa542c73b1d2e3392329c08d0ca60f7a53fc3d9077922b60b088ac94fb0f641e684ee94ab3d9c2b44129825224b2517c88d110208e2516c4dd08ed23ce5448623014322042ed409b8142026a346c68d186914465fb8e731ce2376428888f2890341a457a906a850f12041434a2995ae30ea4a5c9bb1295289e4f986e89443130c1dc4a0d862627447254a0b8b8a281e62c8b4490e739744394a058c0a2d124ffc80113e7))))) (q (q (q (ReplayFast.packedGroup 6 0x209c61b43ab972a2cba1c3c04d186a102c0268c3f0e521c9c2108aad1786266210ec729120a2caa0eac6710bc1070662186d883733f14365405f94e6230c59f87770a5a075a026cc3f0766013461e8c070f921612026cc3b188230d461f83b3009a06e461c87c900be070444081470c1a05145598c0709c22cfc5ee85ef0562153c0e1821d05de20a4225828501060aec10888b903aa0eaa10ecc35187e0ecc026888117ba17bc25c8c07155a0db459f821d186a30fc1d98aad167e241444087c90b0231ac25c85ef17ba0db45d88ce317121084208819d0e2a141a10ecb57151a1ca42108bb083ab04a4348868a838306e45b98c3883731f246038aad06da2cfc3908bfb10fe18345328ce310a22a5c20885ef18d619045ee80c1865e141a026c3b31882017c61a8c3b081a0db424f84e909d6079c2708495009a0bac1b6849f17c221fc2f7895f097228a42108bb0809b070461c82eb07d201341c3843d142a03040dc41c19872052c3068be10f92263425c88db110222bc158824b09f6070c0e0821d162e2ad41088509023a02242cb41af835e07520eecc3d143e0772136c81b10b906e60dc8c38838722d461c41b9893a019420e826d037102c63c286d30e12336202ac1c30dda0eac044806f00aa02c21d9cc3f167e017c61a8aad11ae051c0a6855900be235c0a38c39029a055461f8aad167e30d41d988d700be30ec0a7883d0efe10d4071853a8767257c22d84e102aa092c00088b9076627d45c180830afd116e22d888708521fda22dca290a42257c51484210bde2f744438aad167e32ec62f8a9719c60a8422d8859173a2d6c2c082b10ed6178c284868b10ae2bc45704559987a230c53989a31782262c2df8033120e0fb40e2878104a62c14140819d0ab230c43f6888d0efd235e20c805e916b070c02c81b691473d7461f8c351f723eec7d882ff07ea392a2bfcaf9041d13ee175858709f615fa41ec4b91869144661a89431bb2370c74f82a30a211d96725858d1d2e1bf441e475995121dc236ec5d31322105a15fcc3912ca0afa352cbd518750cbe45f88d7124d07762e384d480bf017c61b83111869017e61f8c37186a017c61e8ab70ad106ee7248e9711ca16544538dd8831f10a42108292803b37647248c371d2e370c2ca801c80bf30ec02f8c3509723fbc7e28c3f186e0fd47d88eab06da250c76a903f0aba31040c781bb14ca1414018825903ba30dc2ae88870e0e257c386827d0c721d644e941dd9cbe415400541bb986a12e47f78eab0375063e61a84b9187e2ab41b68c3716a21d9445c88bf0d4a30d41b68a650bde12e42708c3f186e2d442ae870712be1c34290842104fa10a40c78285065e096445a81dd08691a9661c82bf13b6056c0ca43f58dee2adc1618b0480bf017c61d40cf9d2e39247558595186e0fd42b2405f941205845bc849d06da2814175858713d630fc61b8b51186a15742828a6508be106c517824f152e1a6c620840d115a2d7401880cf162e16044e987cb1146017a332c05b0a11002e7ae8dc30d7e3a5c5ec82af1c920c4c67286dd182612946ec831b1eca1f8451386cf0d960d6c2ca8257186e30fc7b98297003a3ee43358671054a339c36c904b0d4e2a0437890770d4a2d342b584b306321994834906b0b6221dc22b845915ee0c945ca82c50015282650289eb186a30e41b68c3f14ca17bc61b8707110e30d422f8a970d3615e42b98421112a282429081f3157528265ee8b5113c210143408b8b11723282502c4b9186927ae61a8c3b09722f522edc25910be08ea2b4cc3d0dee230c5398bc10b7e2c1219ec2eb175106ee82a8dc31c9239746ec8c371872171461a894303763a5c1898e9f0d7e0abc672855517ca3d747b287e1084615a462582ff1f763f3436c8bd90dba129451386cb15020c8461f8707187641f419e8c3d1f6219ac1528ce70bb526a623a8c3c8ecb0f744e08764916b096442f8aee914b0de41bd8965135d214e6e18dd912c6252233bc35f079a0f12301cdc30636282474b8dc31c920c4c74f8c371352180c08488528c073a5c6e18e4906263a7c61b8c3506362b944d444f9848e13e2236c27d142e1b9c1eb445f85d612a222ec33b061a2a5c15c8894860f26d45ee81d0833f0d3c21283a4832b30dc5a38c350aba12e41f48265114a10d4671816303c20dbc2d68bdd129a06fc18385f113d6101c22f846d116a117428382810c06065430586770cf2067c2108a10913b051c16b806111390c6e74b8e4906263a7c61b825706362812506c06110492816579894f1d2e26a4579883f10a525ce43a8a04832f065c4b949db97c6229240bc81714722ba243eca89136a2b9a1cfc8a507d2338c47540679eba3dcc61d8fd91fb6019c1cf8a3113b50d066008a9100422b543028564854b3d747b98c3b1d2e1a847ec8fdb00ce0e7c51881cb18422834152401d9eba3dcc61d82ff003a0d0443e87ab17d22e5433342ff9bb23dcc61d8c7b05fd0ebe47f83ae981331bc25442979ee61ea44418296858f3afc760859d139620841634be59d2e2f925f5c24b05812f966158b9897c7057c0ad88eb06ee0f725ecc2af0ac502ce02d80b297af144c48281d297ab0bac5e9c3e90951205e4f986cb12ea1ecc40b87ee977f0f8c1de4bb18c1a1f243b483b89753059c0b48c9885ff3a5c6e18c35174a) (q (ReplayFast.packedGroup 6 0x3f347dc8c0110ea04045e6903f15d1019e61e8bc10b4d00c682a8f5d083a038c76a8c351c92370c59b8dd90c063d9403386bf1d2e0abc1898ce518261f845ec8b69094a289c4a182570bde01345ee8fef187e30dc5a8855d075e3ec436781b907561c1c443895f173e1c342108b531f8a00c45ff8b2317e6087c111818f1172075c36e87ef15020c8437d90551fde3b546e18eab03760a5c7dc8fcd12d6306c83a848f063211342b5907120ba40fc824418f910e14840c7876280631c1c210870d155a157453381d3176a00c447f88ab0f862d844b843ab883a038c76a804d1fde397c7e28eab001730d461f8c37075e3ec4163894320aa310461d903f0015019e61d90551f8a3dcc20e80e31daa30d47248dc3166e37643018f5d0d7e3a5c157831319ca304c0268c3f186e0ebc7d886cf20fa3d943f08bd916d2129451385ef1fde15740338e5f0e0e221c4af8b9f084215fc5ff8bf3043e40fc21e43418e0e2b7c2bf40679ee63dec61a89431b860d0461a8c3f058e06e47b9907d12863a5c6e1903f07560d6c0338476875f2d442ae8a7313462f0446183af0af62e120c7c18f04f9087e2408af5043e1a521d5cc35187e06e482a8c4120fa250c7ae8dc3207e0fd41ad8fb11f72070454f8a8120d241ac2d8887716ca11642b283aa858f30f42b489a317821f2c46242118d2233ac49840e381c612e461a411d956a084408e8aa8852707047e684da82773f1433582a481c730ec2a380e280bf268c4618559120a017a071c13b058e30f4125823b17a61dfc0a7882901c614ea09dd03f058e3ec476a8f5d1b861afc20e8e9717b22da415785110926304c25284a120fa04ec82a8fef187e013461a8eab1d6614f44438f7318be2c6440081b906b614b481f90551fde3b547e281b9110e317c4af8a29084241f42c588ff160a10a43fb82930ba615822c5cfc50bde221c34a8c5f1ee6257c514842117ba2cfc83e8f5d05420e9c5ff8bf313962bcc21e887712721204284876d0e8d14b672e89ad12c61ea42968f650b1514f61638fb11eba3b546e186bf083a3a5c15785110926304c7558eb3186a250c72f8c3910a61ea43678f65207e2f645b484a5094230fc83e90551fde013429e8fc50a9d162e29e85d28aff2cfc55682a111fe2f5a2b0c9391389153e7d887a90d9e06e41ad905518823dcc14b843d1f7241a483581c11f9a11641628a8116c914f601188770b32269c3d9452d9ee60a5c7dc8c49153e2a045e68b6b16ca21d459742c7987e01344618c351346017c48285588277092c3bf823b029e04ec61a8c3f009a0b1c4d188c30ab2049c02f42c7987a10d4071853a827710742a3852d009a092c2a7823b129a2ffc5f9907d1daa3d746e186bf1d2e2f645b482af0d6a339460984a51ee62c646ec8c3512863a7c72e89630dfa245c7b286090c16053c0a98c3f167e3aac514853d04fa2c1421089f30f6a22e446581d7058e22e459f905518823fbc7ae8dc3186a40fc02f8c3d1f6206e41af8fb906b627043d981c1157604ec834906b0b6221dc5408e4b0ba611645ca869f16c915664d18bc111862e1447f805f955a2f044f789071062017a2a7c547009a30fc29682a1120a23fc2a743cfa0aa31047f789bf13461eb461e843d079e146a2a7cc3f155a10a40e983b7084114b61258505187114a67d88f650d9e3dec0dc87d50d8910f658c8fb11eca1b3c21e44fb97960da222acc0512551076026841d187e2f0c22a44db95021c0220ecc3f155a01343dc8bdd187e2f0c5d589bd137610741b38c34883b30fc3dc8bc3167e2ab45ee85ef09b6013461f8aad1786293c01b841c89b7040c083880b15da1cba24fc163028e0eca23bd03f187e3eec0e08fcd15021c04232c96b19d207521b3c95f147d027661f8bc3186a30dc04e88690d1216f4304836688b72f0c52789bb147d10f67bd8816883b3fbc81f8c35009a29447d88ed51eba16846e186bf1d56163c5b48c391cbe22243c9873b187e2f0c52789bd013a21bc0a389af12c62fdc45084a50942254c36781b906b63d945ee87b91f8a1074517878c883b17bc61a804d187e2f0c52789bd013a29447d889bb0f723aac81f8f5d15923dcc7bd8c011f7207047e68a810e0225ac0ea8fdb174a27c461a89431bb230fc76a8dc318ee392c43486d70d1215dc0878529119a092c568421f80621482026c04d043e301a164cc37187e162c5a88464809b30d4026821f172e0b245cd85610139102e3d68c3a844724241118042813b30dc61f809d1172102a105c20b0402010a1d3c8bf113e075a164cc3f167e087c5ff804d186a0e9c5c78b9d173615842f78419028e053461c866312be27e451f8b0505910e1e09d88c6859322e416481d6855341a48358877183e3002124c4db09d211da10fcc3b009a087c61f87b90b09087e0268c35043e28a42338bdd0f72257c21087f1187d087e61a84b9187e013461a846717ba1ee45568bc3176626ec205804d187230f41b68c3505520bac23387b9155a2f745e18bb313760e1c0b085870492087c620440b986e15dc1d9421f82c20bac1b6840d11ee11ec23f8ac708ee136c10f8c4c870f0aec20542a9987e01341c38c350552137c1d98b57120a1f040268c3508ce2c141db8c39028e1062154c387009a2f0c55689ed137626f41548c3902c615dc20c8c368767) (ReplayFast.packedGroup 6 0x252c55584910282299454b84110c820302005cc3f006207940f18bdd001626d400e404d85522e9a005cc3b006230fc02b8c3f167e00c40ef81e11052002c5ee81e5186a221c4af85ef14521fdc21084f5178230f402f86090a4212a458288b90f6a2a5c0eb88cb0099015e1f481df03c220a45e9849100ae30f202fc5ef110e2f743b484a880ab257c5148421110e1fdc2f78c41167e2f74591849500aa221c665852108be22e43da8a9703ae0ae434188070ea901563b484a8801700c40f18bdd187e079400589b5003b30145568ba6801730ec0188c3f00be3b546e186bf1d2e0abc61c8e5f1112339460980311d563a7c7598c3503be078441481e317a6250c4b18dd912921ea47ae8f650fc20a5c4f9805513463ec47dc81c117b22da42528a2703723fbc5408321001641f400e8c3e80bf30f44d18057978213d202ac03109ea30d476a8dc30d7e3a5c1578c391cbe22246728c1300623aac74f8eb303be078441481e317a6250c4b18dd912921ea47ae8f650fc20a5c4f98c3f17823ec47dc81c117b22da42528a2703723fbc5408321001641f400e404d900e1eec140401da07e0a5c7dc8fc501420a4c7e680230cf9002e6208dc30d7e3a5c5ec8f5d1daa2da41578c391cbe22246728c13094a00c47558e9f1d6630d40ef81e11052078c00e8bd31286258c6ec89490f523d943f08a27052e002c4378b2516463fbc61f88a3009a26f401b87a91eba3d943f0829713e6017c0dc903f06b6015407b8fc50a9d015601b89bb00be3ec481f8f5d084214842a68fc501420a4c7e68023101101367f78ed51b861afc74b82af1872397c4448ce5182600c47558e9f1d6630d40ef81e11052078c00e8bd31286258c6ec89490f523d747b287e1052e27cc005886f114607045408c3f00be3ec45ec8b69094a289c0dc903f06b6079c5928b2302c2013472582ff0ce2075482486f1169a260c2478319089a15ac22f85491f8a0f9c1f1851b0cd641c415286a6809b13d461c816103be07844148bd30bde2cfc5ee81e50aba117c30d83a7152e1fdc34d880705020d440948133086e2b6c3a8400b8062077c0f0882917a600c40f18fef1cbe3aac76a8fc50015007661d803103ca30fc5568585187a2cfc61c839f009a00c46e186bf1d2e2f647ae8ed516d20abc61c8e5f1112339460984a503ca078c61f85851f6212845ee8aad174e26f401b89bb167e3fbc7558e9f1d6630d46ec8963128625243d486cf0372015c2bb8adf126e12dc7b9829720aa04c47dc81c101b2075400e81470386015481f86c480af370c35f8e9717b23d7476a8b69055e30e472f888919ca304c252803103ca30fc2c28fb109423aac74f8eb3186a250c4b18dd912921ea436781b91eca3fbc61b8e4b10de31ec5968fb903822a0419082ff03aa078c5ee81e5155a2e9c01b85851f6230f47f78e5f1d563b5409d8b6c80ab2f346088101129e199a026cc41006207940f18c3f0b0a3ec47ae8ed51b861afc74b82af1872397c4448ce518263aac74f8eb3186a229c4a189631bb225245ec8b69094a12842c2903f17ba2ab45d390551f623d743d486cf006e3fbc7e2821e8063015402680310f7e30fa02ac04d006230fc67780550166013461f8aad0062301c59f821d054223fc21c8c3500ae0fe40718c0718760a841778bd281c72ed45568c070e4216d45b08b5b167e087415088ff08721834442895904ea317c4218779150606843b5877116861c6c14086c9111d02ce0598c3a81b32a04190903f01b102ce02680310f9230e402a8c3f155a301c59f821d186a252c1a18bdd13ca1cb402b8c0f057607344c2844b0166019413280e302fe04c44c640b38f92301c5ee8ced18720c444408c370496051c059898d056204c40e182250239038e61b86cd076102ce440860d000a141c284841101650156018804d00aa33bc61f405580aa30fa06cd0490de22d3424c90550579015661a8055009a00c45ee8aad12ce257c514842081433dcc7e28599052e3ee40714057987a29cc4d1806711862f042df8b3f0d8229743e989fb160a15444814055858e30dc61c803100ae30ec018804d04f202845ea82c7186e30d401880d910b609644408bdd0f9230e413c849d0296301c6768054814330f45e084aa80ab117c635898d05622a5c20883eb162e0284283800500a9036601880d9180e185206cc2c7186e013461c803104f22134420883908be2a5c122858105b6252c1a180d8867f30f44d18bc108e90cbe1f18226858f00c41638c3b17aa1922163cc3b186a00c464a8c3d05d612a454b860d16a215743e4888117ba17bc20880a118d6101428389bf14ca0cba018cc35006212e2154cd051759095e1b582e8831f1d8436840e39f9a40fc23b8293174a25cc4b540318062038c61f8c37186a013461d818f17aa0b1a111caad0681087e7d881bb1f723dcc61d8f5d1eca14a47bd82a883773f340cac1b903820d6c5408b490dfe260c3ec418f9f8a3b547ae8dc30d7e107474b8bd916d20abc0718e490626339460984a5186a013461f8c37075e3ec425082c7155a41f47b98b19006230ec1f48fef1d3e2f4c671818f187600c461a804d187e038c61b82c7155a2d441cf89af02b606520c7cc391cba17145cf870d01e60cfc5ad855515a624cc295905517fe3d940dc84171ef61fbc540832116ca))) (q (ReplayFast.packedGroup 6 0x268c3fa87cf0f96079400c8d070016017c16b8c35079a2f4c2f781330c16102c29082d109522534415836b1176259454b82590da6024441b886b148e1a6c25889d713be160a099c03117822f744d187f50f9e1f2c5828031001630e400c82d717e62ffc2f78c410946341c5ee80a196822f044d1800b186a241c2a2825b069a0282059c10702121f1c342886b078e1f9c33240a1913e0d4c2c488670e61017e6028018806330fc61e801900160f340188c05185100c676a8dc30d7e017c74b82af1bb230d44a1811d19ca304c16585ef187a002c1e682d71f622f7400c905518822fcc5ff8c051fde3f140598c371c920c6c36f84a10142221c2e2870d1ee6269436583bb095226fc54b889514220e7434d82b900b615cc09d87ef15020c840188c370e1a1d7c3b68133036100c672e842312223ee47e6896b16ca306c83e846b069640fc5e69049130600c20a5ca97186e1c3444385ef17ba1a546628cbb08022d8a09dc79f186d02867d88ed51b861afc02f8e97055e376461a8943023a339460982cb01660c6c36f84a11c9230dc0058c3d003230147e28fef0bde0f3416b8bdd0b4641546208c391cbe128c09d85f307760b44254836b152e0f8c4b2839d090e223412f869b1d56033c7b9805b1222269422e8fb90d960d140e083250c0a2a042d5832103aa306c02a907d0522146c81f9075014105065158a250f5d04ee0058c3d003230141e682d7137e0eea059c019180a30f400583cd05ae30d4059888707760b442548b5506d62a5c0ef89f5104a1a6c02d82e0816700640058c3d180a0b5c5aa8c39113a301461e83cd05ae077c1af83ba80bf2f0c61e800b079a0b5c00c8c05149e26fc1dd4019803230fc4d18a9a804b22ec2904019987e009402f8c370446017c61b8019001630ec61c8b4117ba2ab461e82d707d2280c02681e50f961f3c4d78bd3152623aa02fc019001630ec5ee8c3d05ae0fa40178a03009a19dc0a78b74804b006461e8c350d4a26d45ee804d0f961f3c43e4019801630ec01280191f62168c7b98dc31bb230d44a1811d0d7e1e4c76a813b1d2e0b2c37084a119ca304c74f8c3f1d56017c83e80b300be00641118c3e8167392c59b80b301b2269481f814080bf00645ee800b187630f40128c35187e310402f814b152e117a0a5cc3716821c342f7888717ba28a4556869b0ae615e421081d3112a0e7450881f3084e10ec3b581b10267148c231405f81c6151c1ac89bf0ba9009600c8025187d00de61b870d0c1e2a244da8bdd110e22cc62f875917261012012ca89001230d430789b5155a28a45ee88870bde037c533804d0d0e1a545da81e50f9e2a84349837314b6256c28384370a26151c29b40199f62002c61d85a31ee6370c6ec8c351286047435f87931daa04ec74b82cb0dc212846728c131d3e30e472f896300ae269461f90550266033c4888fb902963fbc7e28fcd02ba3ec46e1813b1bb230d44a1811d1d2e3a7c61c8ed51cbe258c02b8133019e24447dc800b187630f40a58fc51f9a3dcc35f879319ca304c4d281c10b460b2c37084a103723fbc54083211c9230dc755805f17ba31042518c3f20aa0a4481f8141169200dc37f8983009a123c0128319017611342b5800b08f22f7461f804d0f9e1f2c7e28c3b188230e42518aad05ae30d44a18b05061e006415c88950e222a5c0cb84288033397c61c8c3f1d2e002c61d82d70b463dcc82a8dc30032089c1da839507ce0f8c33587ab0a8216aa0aed07d207e06520a5cc350971006661d801900360164567413382763a5c755805f1f623dcc76a8dc30d7e376461a8943023a1e4c6728c131d3e30e472f896300ae269461d800b0b460b2c37084a1187e2ab461e813320fa40fc25c81419f8a3fbc0dc8fb11daa41540dd8fb912221664011894f154a20fc4c982c50fde25d209dcbdd0a6a30fa099c54703ca2f740268aab136a0d62094c7870f16239a08ec2a30d69043e44e81470825038e16c8cc881b33a5c6ec86fd0c050286824803080ab2a04190903f1279002e0058c3a80634174195849a801700c40f1805514a2002a02ac05503c600c202ac05500161efc61f40558062078c02a409d90522f4a02ac00b186a30fc5568bc300aa30dc2ae88690dae0b2404e4055987e002c02a8c3512be119c22d40558062015417682e7104901567d88ed51eba370c35f8c391cbe22243c9856316d221bc0508c3d17a6258c5fb8493182612942508147001630fc5e18953149e26fc2c383b90a920f9c7e2800b00aa30fc5e18a4f207e3d7483e8f73079d02860058c3f00620794050405580aa078c0184055987e0154005803103ca0286602815c80ab015461c8031186a002c0f28b3f110e2f0c23383b705621f7c0fd80e506cd015600587bf18820bac06c903f04f221bc7d88ed51eba00c400581f51d7e370c35f8eab0b1e2da44538dd9186a250c1518793150a304c25284a11fde2f0c61e81e502ba2f7427a85ef006e01545928e5f12c62fdc75989530d9e06e41ad80a1093e12740878a3b038e11bc0da82571419028672583550141036661a800b07662f0c01881e5155a2c941fc40c1955a1152059cdc3186a37644a1859480bf397c61c8c351286214a02bcad310de0c6a005cc35006230fc0058c3b03c2077c0f181e5105231ac2f78bdd180e2ab459f89e50686) (q (ReplayFast.packedGroup 6 0x101c53684d0836b2fcc1e1405783fa392461b8dc30d7e30d401789431bb204743c98e9719ca30f400c800b187630e40598ed518260b2c0be859f1f5e397c4b180571ee6269458381e317822ab408d8fef1346152c5ee85ef188207ec16b84a30b4641542828055049e091c7e281bb0a361fbc54083210df606d208dcc050c1e046a0ddc6050b9a0d141a941b58d7e04743c98e9719ca3b5460989a50fde2a0472f856517ea2fb47e6896b183606fc0da8319037641c481f886083fb30f400c8c390166051c20c411b94c2265c08d41fb84ce13ac1f3831683eb27fc5cc4107987a041c0848cc516ce03a20f3ca23145507560068790839b21cc39e8960838f41dc35b41c3a0ea12ca0dfd0750d6d06ee83e85b2837341f424c41b5a0fa1ae20d0c4a10d95065e63e86ea82ff1ba437541638dd21bba0adc58d092504ce23087fa825f11847dd4065866a30d202bc06500ad044e42989ac8163217c058410f929208ba004ca95001103de19c8c3a81e303c407b4065823a13fa017c02f0032002c56b8c3a805f30d40178c3700ca30f40488bc7134621a42e58c3b00160fa416b8b6706ea155c20340a1933e2cea017cc3d18760194050800b186a006462083e905ae2d9c1718299187e002c16b802f03d60ccc3d8837b138502860598c3e80cb30ec61e80191882002c61a8c3f00ca268c0598c0517822fcc2a581e318520fa416b8b670b220f4c1fd84c306f20dec45289c3057e30dc56688970362047c369883b0a66096443381bf042a083c446826b043202341f084f100b6278c32b4065987e30f461a80a1186e0f0c032870d0032078c61d800b07d20b5c5b389a3155a2f042a583fb112e06c408f86d3107614cc12c88670bb6044c4338c3d0b0a1f3c3838bc1155a0f0c5a0870d132e1aa44f184f1132a18ac08741138f620cf42618b31041e278c308410f8ade0aaa050cc41003230f40058c3b00ca30fc16b80a10b0a1f3c3e5888e80cb310400c8c3d18722dcc61b826503c630ec03284a307de30fc00583e905ae09a419d8349068e044c08788a7047208fc0af815b02c6093c12384f9158e13742c98aad1782265c4d8411385ae30e413280650f6230a41bd830912ca04bc1d4410f986e30f461a8717073611c444087c5022503ae214858481d32dc461e40d9881a038a059c9a3155a2f0460389988143103466440198032301c61f8019014230f45e089a31515028661d8019187e2ab400583cd17ba1f246778aab0f5902463dc880b10f1006600c8c3a80bf370c2d58f7280ab0b5c1e48bbe806326947b94019987e002c02f82d71fde00c45e089a317ba00646208a510fea07943e58091014230dc725824b0a8e41f402a894d16aa1dfc72e8fc501b230a41f489a3001603a433c80eb1129015601880a10016017c5e08bdd13461fd40f28c3705ae015461483e90efe310400580e906160f8202aced51b861afc0188a511d2e0abc0508e4b0626339460982cb0016310402f8bc117ba268c3fa81e5186e151c83e80910f9e1f2c7f7859f0b4630d46ec8b3712863dcc0be876518ba31f40598e5d021e3ebc2a589a50dde3f143f7805512d63f347dc8911118627bc5e7856481d70f8415c830303f903666e18555134630d45e0854b1f5e3b5435f8e97055e0c4c6728c1305963a7c2cf8dd901b2250c2908f7302fa22ec4d284a111621bbc3f78a1f00aa2f3c4b5842301d5043e0f2800b05ae2d52059cc3704ba092c16b84a3021e051c00082b7048209f40d6857907d60cda050c0910e1a00c45e08bdd13461fd43e787cb03ca002c02f82d70032310461a88870266028430585211176065461483e917a619d453d8a7d0a96226c1fd86290c560a04108853307c203a43bf40a1826630d40188bc117ba268c3fa87cb0f9e024444385ef0e1a2d040f2800b00be0b5c62080a107d22f4c5b3817f1076226c3698579193e2502050c13301221c340188bc117ba268c3fa801917fe2fcc6208c350142221c62f85ef0d2a1f3c3e58bc113462f744c284950c76149c1b4804303e609f42bc86570a12102422982070fd21892050c031001630d45e08bdd13461fd43e587cf0122221c62f82d701662c1405041959176221c3868bff17e62f044d18c35032a221c2f7870d00160b5c4d18bdd186a12a45aa8a9710d6291c1ce869b025215cc23181b0832b152c4588a1f0252057414085730cae1a6c58789e882bb221c3868b410da618ec4a0815d13c505fe61a85570cb615cc10881bf01d20f820aec1d9000d04ce61a803117822f744d187f50f9602442f7870d03ca002c02f82d7003204cc0ae8521129a22ec12c824b0a6e14cc1b48c0911610576620803113462f045ee87f50122221c61a84a300160b5c0598c5f006230d45e08bdd13461fd43e587cf01222c1405041338e1a2d0400582d7186a0fa45e9826517d62d9c0df870f196102865a089c704fa20ac4ab86d307fd02460188bc117ba268c3fa81e5003230e40488c3704962532048c031012230e461a8bc117ba268c3fa87cb03ca028429088bb1162287450c8a1f0bde00644a6824b04b22d046838bff17e60fdc2ab84d10a16055c5908a99106e255c4fb87bb0a89028601889a317822f743fa87cf0f962c140188c3917ba17bc62084a30032341c5ff8bf300160b5c0504091968230e40188bc117ba) (ReplayFast.packedGroup 6 0x1a6c1ce81fa837f3dcc82a8b19037d08462668b2883f71a7435541bf98ae01565a78054829730dc0a5803d18721e140df8b47059e154c0fd86e51016221c1eb41fb987e1edc3eb8ba10a1a237a0dfcc37168e0c120a5c1fb187a00f461c8c37168e052c1b481bf14a230ec61f871d0dae17244618bd118660bcc2db85c10a1a14c45758af1046e2c1441685530e3e31cc43287ad0a5e0df45ef8042837f07ec61e803d187230dc386899f037e30fa0fdcc3b03f630fc19941fb94ee26045278bc3187d037e06f89b7136628fc61f40f7857203da0e3c9b503f50476226811d038d082e4038432840f011c1b485fc83fb2eac1c581fb937e1f720fbc35f19ad07b634c8b2683cf1a741c441c3811a193c03241bf8dae30f45a88a5f1186056c23941bb80ba1b6a0dacc371c92282a0d6cc390f122f2a0d5cc39110e18ec27d419598b203c20adc15b186d058e0f288470cc105861988a2911b105765ee88b282b7156c65c414b91aa30da0a2cc3d13562adc25f8b0081f3159c07c41419bb2392462c8a0701f1043e0f3814081f337645a280f9021d038e0108ad501c61ce2094c0e30b31047681f886082372bcc1ed80f193fe03a646e87a881c7008443a881281772fe41e140198fde07042cf801880ab0d6c02a4083885a30e2034ca551621017e2cf816280ab1fbc37d8a8103722d240df8a44806f0da43ca8798805f2234442877e80333ec45f6400b987e002c02f801900aa2ce4034800b00be0064620840d005e30d461d80e3006d01a6005805f003231042068055186a30e424b8287186e0c4459c8c3b03f60b7c20688ad08f211f40b0836d151226d444a81e316f20ae41248b5d124a0cba02fc01900aa0db400583cd005e30d461d82d7187e12bc67085ef0c1e26d403480551876002c6208019053e017c017836d079a338416b84af136a30fc1e283e7060e30d43078bdd0bde132c2608abd01d230dc1888083187e2d044da8895180a2f742f787cf17161f2c55087db11d607bc51787811975020e2278bbb017628bc07889650742020c3a440699872221c27b86950d2601a205dc5ef13c1017e61f800b00aa006461d836d079a1eb4556802f00be221c00c8c350c1e17bc5ee89b51512037c2fb8cbb13c21a043728c9f171607bc317841e80d3221c2f78bdd19761b9444a85710af20024556868113c2107c0f98b9d1032256c289405f987e002c00c8c3b187201541b683cd0f5a0064620805506da13840f184d909d22ab40058c3b17ba00bc2f781fb053e017c1e68c350c1e26d42fb8307057203a461b8b41062201a444680bb180a2a8447582388177113c5dd80f080d32a244da8bdd0bde3104251836d079a331c48a80bb0516327c07b8b8b06ba01a2078c87b11160b5c1e683c50a0a28bc1f1896514f2020c147838e81d30b5c44e824b028e051413d81ed111a0f145ba8768817717bc54489e080bf30d402a8019001630fc5e08aad18760b5c08d84ae80ab015461f4057987a286c10588b080ab30f400c805700aa3104206800b186a00bc61d80e3186e1c345e08aad0236221c188805f0e0e268c2a58bdd05be02ec1bd837912ba106c29b853303f902ee61a8c3d17822ab408d8c37036a1c1c61d888717ba17bc161800b13aa164454b814b112a284434d860b0a4205742b981f6812330dc44b82310501017e00c8c41081a002c61d80e3186e1c340f18495186a30f45e089a30a960b7c0b08b7901e2131411c841b035a06ac29b853308ba23c4074832316cd015661a8c3d178200644d1854b0b3e2f7401785ef0016015c16f8c41081a3ebc6e186bf1286376408e87930ac6415461c8e5f092e0a1c05d8c371c922ab4188903f08fa11e40ad811b1daa3fbc609832918763dcc0be81fb1f8a06ec5a7832706b626943f78a8116921bfc81f9055186a00bc61e8bc100ae002c556811b1fde167c7d78dc30d7e250c6ec811d0f26056c1888ed518260c9c4d287ef15022d242d181b51346152c7558bdb05662fd45f68fcd12d6218402a8e970e6a1ef45ff809080ab002c2d18fef02c200640f18b791daa40fc61e859f1f5e30d401789431bb2415462080551d56150428d805f20e219ac4bd86a103862e1a078cc41003207ec0f1800b081a125c05d847908fa0b7c1dd805515822b1c5164057986a00bc61e8bc1155a046c00c89a30a9602cc02b800903c6081c61d8887058603c4665860b04221c1c5a0870d036a14840ca88bb0b0a144c59888b103e6278c094889510ce18f433987e90c99084661a802f199630f400c80b317822ab461d800b05ae046c4d1854b0bde221c61b8419029e054c1bb83b913aa2a5c1fd86830ae620bc14040f1986a30f45e089a30a96002c61d82d7005e015c4438c5f020e0a041088c35187a2f0400c89a30a9630ec017888700160b5c62f8107050217bc34a8aad02362f740598009058610640a7872502a60ddc0788591152e0fac50886870af22874349827d12b622ec3c04211986e14dc5a0870d19662d4a103c01903c630d461e8bc11346002c61d854b17ba02cc16b8057110e141412c824b0a6e30dc3838b410e1a2ddc0fec28106d2041c3e386090a39015e61a8c3d187202cc4d18057155a1ef45f98bff0e6a2f042a58091986a172c3dc801903c6141412c824b186e2d0436b809105a60a0440785570bba)))) (q (q (ReplayFast.packedGroup 6 0x15e019837906f627d461b815712ba0db461e8c3f1782015c1b08c3a80af2ab460289971669010e0f481f1018d00ce54e836d187a30fc059402f987e015c0a9814f06ee30ec0f1802f187a0bbc5e0803306ee002c0f1802f04a230f417783d5070233845218a5710d6088c1408369040a010a019c901118627041dc8033152e0da42b984430bde1a0a02bcc3d00ae30fc0058a9d03c600bc359890511fe02bc04d857c815f037c58784390ad9015e177800b153a015c0f1802f187a0da402181f3015e30f41b4804305de03cc61e8a75040a30fc5e040f381e6295c1de8a970bde2842079cc3d06d2010c10182010016094417780f3187a0da4021820105de02342ff8a43077a2a5c20240f3997a019461885cf152e1012057c28110d62a5c52583bd120a30f453a8a9d187e13c42dd819108d9026e3738cae80af078c017860d18be30fc61e8c3b020e0a0402b8bc08127193c618407997ba334203bcbdd1215018603b824d00c203cc2828c3880c330fc55680f3187200f4126808b141e2f740f2809b00c2057c057809300f2208c0db40af8a1e0e2c4c087f4813700f461f8aad049a022c5078bdd028600f441280f318723104251812d056e022c126809b088a078405781df03ca30fc5078bdd12ee26d400e414383be0794287838b185903ce61f80c1028601dc61f8fc5155a007c00d8c1107d20f447f7803d049a022c5078aa51d2e3b543d684a906c23aac1b7836b05da03cc7ae86bd013a209449f874d129a2da4038897d04c209ac72e8f73207e0e1427284e706fe0d5c17e8fb11fb21b844978c13037d050e44383d100ee3fbc01e824d0116283c74b8ed5003e006c6ec817d05da0b9c412897d187e40fc6088aad01e625343d68c2d1f8a0dfc1c189451fb23ec461b8e4920aa050a0bec0770bde3f146ec83d11fde00f4126808b141e3a5c76a801f00360a2c5ee81d50f5a2604254836b152e0e7450880db051a0a041b481990a2e3ec440381e5138630dc7249055207e3044244814280fb17bc03e868282873dcc39e82af10e633941658c1302fa065410c40db8bde1eec46687eb0ae6169403ec69b03cd01de5ee87c900ee30e443f807d001600f41e8808b049a301c06d897d03be07843d68981086a30b44148301050612a455c86f90bde2a5c3404119801621fc3e48bdd05d6117c5e987dd0c2e2a5c2f78cbb109e20cc42587410601027e03982ac80fb01f401e800a80fb01f45568c3e80fb1f2403b8c3910fe1c8403e809f0116002a04fcbdd0f92283c520407d84b2093430c8c3480f301f403c820c810f00f400540778016093460387c917ba01dc6768aad187d01de005803d011625f408c807707a21f2462084a3010e087c0de89bf17ba2af428a838d015604b4049809e8233002c01e808b12fa024c04d87c911023104251812d088a0adc15882210286046404f421f897a131c4be41bd97ba013461f409f846607840de40938126027a043cbdd010e0ae410f89b50bed087e5ee8c41180e002c01e808b025a1f24126821f055a2af4676897d1302175210fc0db0135021e005803d188204b425180870882301c55e808b0f922f74676824d0135065614a8c391cba17140ca41f595023f34190896b023906e6834906b0b622bdc4dc83251275047660d86ff0372047418c419b87b20f440cd8c3c83d7272461e41c3807a077c2a1409f813e08320dac0231311066e61f88c30389065e74b873d055e21cc6728e5d187230dc72485c518b207d20c9c3130f4e00f474b40ed946628d45e740c7810a03b4063417f829a2d5a070cc3d07a20382099cbf516062ee4099414b832e24640bf41359cba06d461c40df987215cc0958778811f2fd4022c06917722fb2002cc3d06d20a042fd800501de194a01ecc41043e037c1b68c3d04222f1401e8c390ef60df461d814b187e2f440c9804501b2311404740458296094410f80df06fa0db401e8c3904221dec61e8c3f17a22cfc461840f03260b94103886d0e3a2c1402284ed023e28ec1bc837b13ea08bc390838714e204d40238039125a07ac1bb870313361fb209ac105101a30f44618b3f17a230e43a785fd03361a74571879b026a278a022cc3d06d20a042fd85fd046e070c02287a4840f30f4461872115622abc2868b050afa13cc2a68206811f087c06f836d187a230c59f821105ca0df4117814b04a200f461c8045011e17f43b38369123a088c427861f0de9088e2b98c5f044e1de206fcc3b04461eb41ea80df187a30fc59f8bd1138200f461c82110b921dec38e819306c633e448286130eea0a043f188e28447084406f8c3d045e00f461c87210446052a06fcc3b043e29dc108803d1872302c3908c3f0462112c61d821f14ee0f4401e8c39142a037a118cc3b043e29dc1088c0b007a30e43908c3f089630ec10f8a77042200f461c83d1045e238450a8a9711e61dec311840517b908be01e8c3910fe0842113c6a30861088e61f880d167e230c5e88251007a30e44cf8a5f12021cdc599808d011e1a3425a86bb054e1b54372810d113216da108c2110ff2088a108c21f029609441088c3f1876185c19981930f59088e61d821f187a29dc1998c3e843f30ec30b87b9118a2f0c61f4219934a01520c9c03d18721c740c941fb87a21eb41b78c2d105210d401c88cf077a016c54b85ef0d06) (q (ReplayFast.packedGroup 6 0x9fc25c8034808329dc1df80d507e20fcc115834f074a109440d82288073002c01e81e3049a010401c8c3d06da13841e8865d011605ac4e480e100d6255201ccc3f187631042068b3f092a0bac01c8041001600f40f1824d00ae0de41bd895d153a23dc02580751781015e02b89a280eb30e45e2837d06da30fc46182eb00ea0da457e85a90bfa00d41de8065063a2a5c0408207163a10542f5892d0502080c50940818bae13b4476811f041e12ec2f78449142501d60d78781163e2c3404181a9034616da02bcc3f178230ec59f88c30072015c02585ef17ba30e403a8c9f0dca16dc0e4880480eb17bc1758b7d06d22842025c00b0c4e325201cc00b0072189c00288f3187629dc32440398016078c61c86b3000a30e42b980570142012c61c8039186e1e2402b80050ae60d9403a864d001601040818105035a028433481370d3a328c28589c9033a20cc61e8a9d02ce05a41bb80a307aa02041cc83ad11b1028e58a813e80eb30e40508573000a15c461c404b8bde1a0a01cc0a1000a30e42b981050206015c0208c3b0162195c1b28c4101b22c5405c8c3b00ae30e42b980b118820364175840d11f211fc23d800b0c9a04c408a8657130a1fcc0aa804b008209340888623187a0f2c03a8a750b9e27041bb88cf00720cb4062843f01462b1a05cc779030a04dc34e87a503d502c60508005187215cc00587f3027a1e82050c00b152e2a2461d867f05d629dc1de8c3d07b201d661c857300ae30fc59f877711862c540d286570272249a025cc3900ae002c0f1839714de09140b3816902ae30dc1bb81ad0bde01d454b804a80eb30dc3c4800500ae23243f5883315fe142a025ca8900960ee202bc00b03c6093444680c708a230e2020cc3b000a0104348800b00ae30e431386e314ee30f464a4057987e0014020800b018e317c31a860d153a1fcc0ab8532808330fc00580411872189c02b8c3d1929015e02b82eb1875015e00580411872189c30688d307fa002c1b688e1152e240460281c714b50106005803d049a010461b81550fe6015c1b6820907a2022c05c88e11876104434b80cd0316310420688f680af015c1758c3a80af30f403a800b1782015c0208c37118600143f9860d13aa0284058828081730bac61d40b1987a002c4ea8bc1186e230c00287f30c1a3104058864f0c7e17bc2418c3b152e036424683b8816330f450d84d4814330f42e380a1031a1352050c68f106a120c54b8a49167501d602b837d187a230c1b488b1187a2f0202bcc3d015d010600580c700ae01d40508c3d0c1a30ec175804101620a02050c00b007a078c126865d04da1f24158407580ae002c61d80750e9629da03acc3b05d6015c61e8075014210445b340a180ea30f446080050016031c6208c3b16820bac084810b00ae1834050864f0172002c327808d00ea30f44608005007a310461d8b410216015c42f860d03c6093406c840306d2174408f86cd041e0d8c10d40b9924e1de402d841111e9028661e8369134613c203acc3d1182002c5a0863f0c96191403a800b0c8a192c31f8c3d1182001401e80c7188230ec5a082eb0216015c42f860d03c603642018369023e1b34278899f017101d6493823509e2268a02bc05705d630ea02bc05700162a740b3816900ea25dc0e3815c80eb015c084810b00162a740b3816906ee1fcc0028c3d00ea2f044ea8369118220ec26a80a10c7e2a5c2f7848280af002c54e816702d20ddc3f9800500ae30ec1758b4101221a3c2f284f70fba270461e8bc111860772063c88d110a0e5a05ccc3d06fa0d8c4ea83bb0af202e43bc850f0c7e135203acc3d0016015c31886350c5a18dc3058639112e286c278881106c501ce61e8c3b0083041c66280a0800b002c01e824d03c6001461f8073187a0384270820907a2022c0b5846f0722047c03780b502b201040778c3713922d041ee8a630762075c32c8a9d02ae1762039c073187e001403a8c390c4e2dcc61b83dd123501d60578073187e00141ee8074815f248c61f409f81ae121203ac8c3167e2f044d180c1096a2a1a039c073187a149461d4073800a0f744d18c3f178201cc46180af013e2d44002824d00ea0f4438f84b5033616a42d786d317222e8c35789dd02e206a40ec87fe80eb230c5a88075077502be1758c3a813f30dc61f8c3b0fe6149461e80b280e700140a88c3a80af1c943848a9c806729cc1ef4005987600cc1bc837b13ea25944ae836d06fa00f40f1824d09921314261800507d230dc5a38157187230f4001878902b6156c08f850b00c6195461f80c111862ab45e085af077a1b0c04f8828800b0de41bd803312ca27d461b815700ae00f461c8ac500e6130c4ae8b4706da30f41be81e3049a00144fa8c3702ae259461e86f3015e23fc4828429187218ec3728b0b13a61b1c58240af86d2197c61f400590b200144188280800b30f40858a1b117a03fc57e897d0009026e74b8e5d1c9225bc61c8c370b8a26e43d382fd19ca304c18a8ed50e66239203ac6ad11261aea039cc3b07d20db461e837d00e60bbc2e78c3f131501ce01e837906f600cc4b289f5186e25740f1824d00ea26140398bdc80eb30e417b40738bce0db461e8a1f18760fa41be8a110f8e0ae404d807500e601c421f84bb041e135c046881f0cde180204dcc3b06f60ddc414802b066d) (ReplayFast.packedGroup 6 0x9340bb89a30bf902d603181e5017d02ae61f80b5167e0234287806f1872171461b80ab029e02e205ac06b00de30e42e28c3702aa002c0b18c3f011a143c05d806f187202c42e28c3702aa002c05a8575102a046461d40bb987a230c05f40b58162002c0ef81e10d6202d4035800b00de30e42e28c3702c6055461f808d0a1e30f446180be816b1f744df80ba811b30fc0378c391ce639c43cb879d00d602d40468c3d17e62ffc2e18005187a230c005806f1872171461b824d1ce22f744d187f50bfa05dc5ba40bf801601bc61c824d17ba07fc0c184fc811b02d4005806f1872171461b81c3015601ac005806f1872171461b816302aa001458d8c07011902ee0378c390b8a30dc0aa800b049a02c403581ff17ba058c2548a97100d023604686b117ba07f2055c0b100162cfc05c80ab185a30ea05cc00500d6341c603800b00de30e47398063090e07944468bdd030e07f43a9875718fd02d614481cb0162002c0378c390b8a30dc40a824d00d62dfc5bd8bc116be30f40e183d101120d7c0558c07090e22340fd8c3a816728dc49040b1980a01aa037c00b00d6301c4a3886f186e2f740f280051a0e39cc73887a300de002c0358c07128e21bc61b83d117ba077c0f28ccf000a2ffc5f98d07187620a430b805703fa098c087406f987a268c0378baa8147415408e40a18bde0da4523408d8072002a031cc07157d003e005806b180e018c009800f002e077c4a2874d12ca028a031c06300d60284603800b07aa02344488977077a08f454b80ab090e2f2444680e70249023603580a1180e002c4a38c390b8a30dc5aa82d71875018e61e80b1134601ac6038bff17e6002c126803d1ce639c403189a318d213d2031c9471872171442a88150f2e1e6461b8175011a171461b8e731ce2143c5c08b7b00c608545008500811b17ec04689a90d1902c64d1806b180e002c126823b10c613d2055c15f02a6028e47e8c3881433014035c06b187d02461378229045a09ca035c00500d6268c54d40898e9202d4382408383c6020a040c6af0a7101ae0028081187e01ac2878aad14cd01ae61f808113ca020c0358c390b8a30dc738824b001600f461e808b041e05d455f408383ca2f740264081987e30f41b88083010226d2041c06b187226f4514888e8103002c61e87dd05d630ea03acc3d09ca084c069839080e70194496406f8bde1eac1b48271177a291c7398e7115062a54267406b80d6002c4d18c3d136a260461d406b800a002c5ee806b155a30fa035cba700f23332025c6e509161ff2020ce97009500e60068015039d00be61e808907460e42014c9b50bde082a013cdd901f100160028c3f005202ca012c24d0e86030a003c3d500d5001661f80390016189c61c80c10016001461b824d03c62ca461d87ad07aa00ba002c029008229cc556800b008200f43138c39072e22340128075004e00a40f186b3187601bc0398b41049a020400384f1011a193c328800506f20dec3368b530806020c41d4005804a00140058397111a010431380751872009c61d802900de0204039800709e218fc5be85ef0905020e08f8aa2800f00a4020806f00ea00e45a0800b03c6189c61c86b3072e22341268a1b06d202443698b29010602ec57d89e3000e076428c408380162d2c01740818052268a012c00b0052009c0208627187218b431b89a317821c1c01284ee80eb2d04020800b03c6189c61c86b3072e223454e8029000a155c62f8789187618d431b86090c1e1d4431c806f0d9a25140a98381151d01be17782d70ded0106005803d0c4e078c61c86b3072e2234014824d00820de41bd866d186e30fc037811f00ea30e400185730f1230ec32681311186132426284c317822ab415680630d8501d608f8b4106fa230c2618aad0c8e083a037c00b0052078c020837906f619b461f8c37155a2d041f6406b9832187202bc5ef03a2157c5084041987e0104017404b97da038c047402f805200e4013800b0c4e30e41cb888d000a268c0608bc118761eb44e085a90b5e012c01488c31782002c01e89a30072189c61c80c103c62ab461d89c1123e009c4c587ad0b522cfc1cb888d049a001457c80af038a175c10782ef04a62884140802f152e15cc22189fd0d05012e61b898b155a2f044618b3f038a2adc1fb8b050ae6110c0b987788083010416b8c3a808330fc00583d50c4e00e40f18c390d6600a41dd8041186e2d046028aad166a181c48980ea8083002c1ea83bb187e093421780be804f002c01e8627153a00e4126820907a2022c0b580710082030c013817b02da05bc0918120808312e40058a77187500a601c800b007a078c1268c3d06da138410483d1011605ac070811f072201bc05a827f006a0104066803f00520ec454e862700e205b40b7812302410106005803d049a30f40b581e309c20db41e8808b072201bc07080b504fe00d4002869700822af40558c3f00961b8c002800b187a0f4401e824d011605ac0f184e106da0e4403780e1016a09fc01a860f0412047c01c8a9d0c4e0e5c61c888d0d6613dc3bc85f10b5a27d461b81b10eba2d62025c00b187a29dc61d4041801600f41268c3d02d6078c270836d07a2022c1c8806f01c202d413f80fb01fa000c32e80d3000a279c0208c3d001600f40f1836d07a209340b584e101160e4403780e1016a))) (q (q (ReplayFast.packedGroup 6 0x1c1c00e82ef024e0604022802d0c6a12a429b8a97007e0fa461d402d801630dc3838181049a022c09382ef0e1a03645a0806509522d4c54b86f3007d00767558003186e1c3461e800501b22ab45a08e4912de002c7d8891b0a26149c2958ed501de30145ff905516b630ec7b9824d1d2e3fbc00e806101160abc4df8fc5006a3f145568c371682144c6028e4912de246c0778e97055e3fbc7b98c3b0e1a149c5ad905517fe3b542958707001618d4318863716ee04ec29b86390ec21d6c3ab89d10136031c3d38b4f005a20fc4e582d5139a288c16b8080805b00b431b8dd90a420d8455d402d95e604d4018802c806b371401a8065062603440638b4f00da25343b9876f03ca1602036ce4912de3a5c1578dc5062633946098c371d56002c0c988e50f5200c43f78a81064204744b58fcd011e166475f8ec10b3a2fa441085730f120b340c44045980a244c071403f97ba221c2f78895073a07cc06d82810852201a016c5990fde2fd402281f4803b1eb461d4003800a000c00e800b187a30143ee8783193a30ea001cc3f003a00b40058c3d01160f443a4850f04aa00f4001803f0112026404180f30e0a209405481c6805b2ab41fc8103001607942ba800b003a30f40a68c3f02fe200c17787dc8007002c61e808b003a30fc1e889cf0006051c0bf8c390cf6254454b8025145200b2001c00b187a022c1e889cf187e2ab400e800317f619ec4a88a97004a28a4016caad17f623fc5b7888e8007002c07e8c3d139e0f4461f8aad01e60954045801d1872042461c800b187a022c1e880cd139e30fc59f803d01e6095400e80c900da000c0058c3d011603f41e880cd139e30fc55680f3003a000400b80ff0b362a5c61d863300c20094037870500da02dc61d8c39187a0a74053827f005a0c342518c408007209403a81070a1e0bec044870515b225f413d872b04fe11bc2fa807b000617c404a8bdd010a025c64f819e82131d241c983f9020e02a40f281030002005c2cd82c1152e00940374107904a002c556825507f2040c1608aad07f21f3c0058025155a0fe4005808514ce1f344dd8b050a4209f45ab81170ef1040e5568b3f043a210426f843880df002c12a83f903ca17bc03b806f0486182c48740ff85ce30ea07ecc3d00160f4425c84e281e730fc556800b187a00741e8874501e630e40608bfb05de19ec1e08a9711de016c443869a81e7002c0a48c3a803b002c61e8c3f003a079407987cf0f96223c61c80fd029230ea07ec9bf187e00740f28c3d01e6002c5568a6705f60d7a079c00b180e018c4a2815306bd007661f8c3d001626fc12a8bdd00f21fd400e850f03860dbc1b589f5090e223461d87f701e503ee6778c3e81f31e9c08d40f3930207ea077c211001503b652f8a7e81d70fa461d40e787aa066a013c0270225038e5ee83e481132d7c04440e1829630ea06fc24d0015033612680cc81b30f440054079980e01e2030c00b00c1035e01e8a3c808b011461d40d5826630ea047c08f1875034e01e8e97055e0bf44b48e5c818f339416588e88127024c61f40ad8f9e1f2c582409380160dac61e8379178226fc0498bdd11a21fd40f2894681270dac61e837901262f744df8a5d180a02b41b08c3a815b0de44df836b187a2f04468824d17ba1fd40f2823f111a00045c28a5d180a024c05680c714ea2cf461d40c7920a2cfc61e88c318721c8c5e08bdd0fea1f3c3e58a5d17e62ffc547806718c6043450c8a1d01a5024e1b58c3d137e002c1bc80ad187e020450e8a191782031c049824d0bde2f740008bf317fe1fd45c284f50f9e251c11f8ac3187222342bc80d5143e30fc003861d14ea02bc482897e81ab1a0c06580d38dca1e3c32640cb9872286c50e836903da2d6c09540c786d630f41bc89bf153630fa062c8870fa2186a049c36b187a1f245ee8093187d030e7248194817f2a5c52683bc8177257455f40b982aa15d205ace5f010e3a5c17e403d807a002a059cbed014b3f142cf8be6813325f464240939782301c5568adc81232d1c2bd408197ba197c02b4029951205845ee8429110e15cc014402f812605e40f28a5314b2023461b8c3f18760bac0178845012500be01e824d000a2afc4a3823f02d2059c5ee80b3016a022c1af81f711c20f9c310860f00ae1abc0408c67071200d44d085b90a1e02240178075014a089404c8090816b30fc5538c3c81670f541e881448127024c5ee40b18ce209da055c8830081024e0028a5314b2013461f408d936a05540028bdd16ea007461f4079955a01e2039c1d700e5013e00589a3187a30ec4da89808093012402780cc810b223444085e880df2f742148bae80d7003c0e689b91bb225bc14d8e48801f01bc61c85c5186e02c40058815049a01ac603800f010a0dac1b789f50cda121c44689bf03be2f740fd8c3a810b002c058800f07a21eb461d400f801e002c01e806b17fe2fcc0378c390b8a30dc0468c03010a2f3c1268e71187a22f4055817702ea02cc61e88bd17fe2fcc7398e710f2e1e742878b7f176e25e4490852f0196261c049870a816702d407680b2816b268c2fe40ab987a002c002806b1a0e018c0f28bdd187e2f044d18baa811b002c035808d0a1e30fc0558c3d118602d47398e7100de30e43cb806b17e62ffc3ce80ab187a170c61f88c3011a143c00585c5186e) (ReplayFast.packedGroup 6 0x230c32f898b00a5006e0028c39001217bc0518bdd148e0e744358a19112e06ac5868b5b010e012c0658c250141005600580c50dca1fdc6668c388027028c03c8c3e800b002c00280a3007a09340098c3d0116006c602801512fa020c61f401b8016004c0018c3d07a206cc61d401581462f74287807b187d004e00980a317ba02b403a8bc1187d004e61f800b002a004c61b8c3b007a3a5c72e82fd000a007c00d828b01462f745e08081011230445a080751fde2c240f287cf06c2230c25a81b300c23ebc0274013801630ec1f480050516028c1268bdd003a018461f8bc1010201e403a81e5015a08fc1b08945167e230c00984b514e603b441480dd073100760518bdd133a01d45e08c3e802b028c00a8085187d005600580a3049a2f744a681e500ea2f0461f40139782230c63140058016004c02e8f5d1ee630ec018808f014600f474b824d17ba3aac61f903f015e00145e088c3010202245568b3f172a3b5403a8c331fde2ffc5f981e50f961f3c056811f128e034c25a8c391cba140c3d680430d662da4049838510e2147c4e18faf18c62d6c61b8e4900ce026c01f8a7314d62c646e282d51002239400e855500ca00b42cc806b06b62e940e080b105f20252009c00b00ba30ec018808f014609345ee800d00260054142807f07d230fc05780051782230c0408aad167e333c01c893f00ea30b461c87250f9602b428f8c63096a31044c28033013e01ca011cec100461674410852f18c5013e61c90551cba167c7e28f5d1ee630ec01e8e97001e3aac61b8e4900ce026c3d380c716322d3c400804500aa2a0482083210e0e025c58280a50dee03d402740678016093461b8e4912de0c4c4e88dc50622141202ec00b1876023c1b08081187d011e005809305ba2d2a018c00b0062011c33f80ea808f30fc040808e806330ec018808f00ba002c0238c3f16a20fa417580ed01461f243e7801703ee262c03380ad095901760478c3f1782028c5ee807480a72c4c31d8b2303b5011e61b899d01462f7461f8bc100e900c6005816900220a0c006808f014609345ee80a9187230ec0dd82f100a6017447d85f9186e011c05383e903fe03b43fb8c41092a2d1c03782f118822d1c24a800d0022029c0518bdd0bda01c401880aa80df01c404c8b230f4a01bc055403196462c7401840ab98821e9449488f513b20a2452382b48153023c64a88a680bf028c5ee8acb15b6017a053c00b03ca1f2405d408f814e028c0478083187d023e0058003049a02a4051808f187d02a600b823b02d230ec0058003187a0bac0fb40a7987a000c6028bd51875005e0058013002e077c05d40a38146268c61e40a3987626d44c0800a809303942bc8160800b0014024409d800a03ea04cc00514d101e60028078812f001408e4055800a015204ac00501450136002804c811f00144f24089800a2972043c005184d02160028a9a81030014553407b800a24d203bc005115101d600287f480e30014462405f800a2eaa018c005174d00664418b191f8a00c400c403b807630f200ccfc5003100b602f802c80df179c47a4019803225cc3f74035825e00d2036c801034100c674b80f111060354094803080d73a5c3d3811b015500760438e97003901467558e9702820142032cf5d11063dca02cc0c3186d01466ec8599036a033a027ce9701e202aa024c003180e2ab45e08076808b167c4b6403b9f5e02ca01acfcd08c900c65818018805b3ec47e281a08007000c61f401d9c9230dc189855501f1000e0018e4900163ec461e8005003a30e472f80b5010e3a5c61d8f73005a301c60280251daa3fbc0f281e103be003c04e806b1d5620a46168dd919ca031c03087a70076057c0288fc518b2304c7ae861b01a203a444186cf0fee2d3c3f7803515020c8482a811c805b002c61e808b155a000c61b8b41005a00c448d8b2b01be055c0228059003a30e40058c3d011600b401880df000630dc48d804f009226fc041894680b30e344df80830475013e043820f009e020a024c46f187a000c61b8045155a2d0408f84ed000a2ab40018c37006211a44c28b4116561c64389801d1872021c06f802d1876002c61e808b0722022421080830132074c02c804901ee1c42022c3d1001500c600588ff120a30ec0028bdd0852185c026402d8a1e00145568003186e0fe453387cf0f9626ec4864025928e002a00ec0310182002c61e8003186e0074045870d01b22d0461d802d17ba2cf44c088870bde32ec2418b53008e009201fcc370e1a39244b7800b0f4e064c4e88dc5129a02f40c78b8c806b2e541628bee805b002c0018c37000a0bbc48d824d187a00f40458c3b01821c3422582ed185a40fc7f78ed51d2e39244b782af05ae3dcc1738825129a27440638c9d1f8a3ec43c1874d00e2083c1bf8fd9169e0d6c7ae8ce518262c6472e8b410efa2d4c82a8c4100c22e5475581bf18ae00b2018c0c11fde000c724896f186e001401e8e97055e140c0058c3d0e1a2d047d88c3b1ee6018401882ef05da0b5c173844b12363d7476a8c4120aa1df45b4874d049a20945a9894d130230b45ca8e5d13a23f1403886e119ca0b1481f8ad9169e304c1ad88c51d56212458c81bf100200b2018cc3d01822a5c06c83bc805b41a483587ef08ae2a040dc8bf1023900760018c37187a001406c8aad0016)) (q (ReplayFast.packedGroup 5 0x2f74051800100ea2f0461f4001801630ec00285ef0f9207940038003014609345ee800107aa0b5c61f80af155a0224043802500c62ffc11f80bf00ae30e444680a1006e1c943f587bb0ae6032c2d2400180022ab461f40018f9e1f2c5828c3b000a028c0048001012610a4006800b000e079400180a3049a25340428c3e801b30e40248017170200443d64009800e000c0048081187d002600580a3000e000c5ee80871eba1f3c3e58b051ee630ec2cf80050bde3f143e48ed503ca00f474b8dd90e7a0abc126800f1d563fbc009823b047e251c4468c391cba21cc0048a85018e41546098b19002a2e0400c800b1ee63d743e48ed5007a3a5c0028dd90e7a0abc0f2894710e62a146098b19000e30e482a80c71d561e9c35980091cba093411f888d1fde028c0018bdd010e1f3c3e58b05187617bc7e2800d00fe30b410b8faf100201b40228a810642025c61f80a5167e147c4618b5b0036028c011401b95e6220c034803b0b323e1c7c4802102022b544c78bfd0096009c19f8dc4803309ec414866d050600ac61b8e49026a01642148b47094e31640708019116e1cfc4c28b5b15020f1c190809710d628440528a1900d6012c26981da802f001c00180a3010a30fa00ac0030146021461f40138f9e1f2c582800b1eba3dcc61d80070006167c7e287c91daa079401e8e97000a376439e82af001e3aac4a389451cba21cc61b8e49032e04d402c80c718b22c6444180e120aa00645408321012e30fc05286f7008237147d7805100c20c7c01a4011801630fc59f80e6800f002c0628bdd0bde001c0068011014e069c15882f5002e001c0068011014e03145ee85ef034e0bd400a800b020a001c0068011014e00140628bdd0bde069c17a8013187a022c1e8861d00fa23343f587bb00b605944778c37168e30fc00580a317ba013412680771646177c02f8072802b30e400a8c3d187e028c5ee8bc100e9005e00b83d1001603140068011014e2f742f781a705ea028c61e87e506d2187432f8c3e802f17bc0518bdd00ae187421540158016041400280c507a2187406d4013801a00440538c3f01462f745e08074800f002c00285ef018a028c5ee8007013a17dc459808d005e2a2400b8c370a7e10143218c9f002a07943fe894704da30e40248029000207e40f7827b00fe329c06b40078016004c61d8017185a30f4003800b0146251c27a8bc1187d001e61c82eb188203140518bdd000e002c17580c50002011c04982e913822df4237801b03ca10a405c8091186d006e0058c39000a17bc0518bdd00ee111c3f28b151039001e41280b90d6630dc00d80070c3a29d45a38c3f0112) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084000806000008000008000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084000806000008000008000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084000806000008000008000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 159, 183, 205, 206, 215, 230, 235, 243] 0x8084000806000008000008000000004000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
