import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45282d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b324a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3ac738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x122814)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x129822)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe35bf24e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220430841) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4e891) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x108175) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x106605262))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x123816)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e4748d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12a8a4)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda1341680d)) (.fork (leaf 0x1111a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da39452865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe5dc4250)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744c821) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43582d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10613d) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1962ac45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a626c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c244)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112a23)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xea5cd252)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe45c124e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822844f891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10f18d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a16f) (leaf 0x132834))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e879) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20238440861)) (.fork (leaf 0x1622b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11d88a)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x107169) (leaf 0xf5de4258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120810)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d2394628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf0dda256)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba24c)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63857)) (.fork (leaf 0x10616f) (leaf 0x107607262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb4d62234)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b839) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdbdb024a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac556))) (.fork (.fork (leaf 0x104169) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x72064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c678af)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd259d338)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394628a5)) (.fork (leaf 0xee19c2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x128820)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1121ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd5da4346)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xced96242)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e))) (.fork (.fork (leaf 0x102151) (leaf 0x1de3ac678cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45288d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x15629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a625449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122894)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1298a2)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc8589310)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea19431825) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8569236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b9370)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4b857)) (.fork (leaf 0x10116f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb4561234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xecdd2254)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca31452865)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10813d) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd1d9c336)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xeadce252)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xca58d240)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf25dd256)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe25bd24e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043e861) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc678af)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xce595242)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbf57723a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f460881)) (.fork (leaf 0x15629451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15626c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd159b244)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120890)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf15db256)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba372)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c63857)) (.fork (leaf 0x108a0f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd4da2246)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeddd4254)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2c45688d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f478881)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x105169) (leaf 0xf55e3258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x103175) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb836e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c63857)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1288a0)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12581a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd65a5348)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x20220438861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcf597242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x104151) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x16629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18021bfc329064a07f21bec7f515721fe21bdc38308f10dce430837285bb0b7416f81f686f305ac421837390ca07fa1b4c6250c010d8e50386ad15421a9a1acca09094a01cc0e142cd85b60b640fb416b941620fc0b5884285930b3416481f686a30a9415581fc869f3a8c759426b84d633921a5c26b19c50d261358ce0868f09ac66f434584d63372117c22f17f10d0e1178bf6867b08bc5fa4331845e2fca190c22f17e108c61188bea85f708c45f442f984622f9a178c23117c90bb61188be2846708cc5e642e984662f2a171c23317910b561198bc6859f08cc5e242bd80162ef2159c26516d50abe1328b68854709945b342a184ca2d9214fc2491691094e1298b388537094c59b425784ae2caa133c257165108de58d8267046e2c3214bc26716110a4e4ff851680d327f4034403793fa00da125c24b14190a464cc855f0e1d0a2e4dd82758f82235a139c2d503ed09c630f86aa84df1ac4306868e84db33dc3e18cf884d733640008cda84b72f3c30a8bd0804b09fc0128286849f28143478a850d19093649f88e084832d042b08b4280ef15c403b8a0884672f0410b8bc284632f7c5f080f18c56281c078862d141104a65e78a4d17a104765fd8bfd023a04a45028651140d08be5f6821f17dd02ee5d78bad148e2e1205bc0b71731002e0058ba9173208b4005826304ca2ea405d8b5b16d62df4005826504922ea405d8bab17222e4c5c28b7916d209ac5ac422d948a2dc205dcb9916a228e45a9400b84da02ec1328b6d04c62d7c12d8b4f04a62cfc118822f04660904126822d00163ac47578ace8017002c56e422d845a2baa126c24d15e909061208b02846708cc589422f845e2c8a118c24f166102ee13282630492094c12b8b8117062dc45b58b5b16ba2d4c5a58b39165609bc11b823116162c345838afb01762be2137cb1b0b862c5a136c26504c609245ca8b97170a09a45be8b6b16ba09ae5a48b41146a2d0a134cb8514822dc2133c26715ee082457c426784622bea132cb61043a2d8a131c24904b62d32124c26304ca092411b8231163a2c7c58b8b0b161a2c1c57d80b915f1099612b8b2c84c7094c59d425b84b6095c1278b2e84b7094c59e4257964a000c59342539666084459a424f845e0924590422f846608bc5884233848208cc5804241849a0904579424d849a093c7578ead1599093e0058ada849b08b45744249845e08dc587422f846608bc57f4233848208cc5784241848209247568eab159509260058ad8848308b45734237845e08c457e422f846608bc5774233846608dc7558ea9159108de0058ad6846708b45724231845e2bb411882331d4e3a94562423380162b4a118c22d15c108be11782311d523a9c563423180162b52117cae3045b280456f400b93fa2b42004c0091506002a114c0091502002a113c00914fe002a112c00914fa002a110c00914f2002a003c00914c2002a002c0051452001a10fc005144e001a10ec005144a001a001c0051446001a000c0011442000a10bc001143e000a108c001143a000a104c0011436000a0ffca0313fe28520feca0113fa284a0fcc9ff140628420fbc9fd1402283a0fac00b13f600220f9c00b13f200220f6c00b13ee00220f1c9e9001507764f3800a836f274c00541b593a2002a0d1c9cf001506864e6800a833f257c005419b92ba002a0ccc95b0015065e4ac800a8327255c005419192aa002a0bfc897001505e6449800a82ef1f5c00341758faa001a0b9c7d3000d05be3e8800682d71f3c00341698f9a001a0b2c7cb000d058e3e4800682c31f1c003415f8f8a001a0aec7a30005051e3d08002828b1e7400141438f36000a0a0c795001504e63c8800a826f191400341358c86001a099c641000d04c631f8006821f18f400341078c76001a082c639000d040e31b8006820318d400340ff8c66001a07ec5f9000503ee2c2800681f3160c00340f78b02001a07ac57d000d03ce2bc800681c715dc00340df8aea001a06ec573000d036e29f800681a714e400340cd8a6e001a064c535000d031e2998006818b14c400340c38a5a001a060c509000502fe2808002817b13fc00140bb89fa000a05cc4fb000502d600384f9000902ce00384f7000902c600384f5000902be00384f3000902b600384f1000902ae00384ef000902a600184ed0001029e00184eb0001029600184e90001026600184e70001025e00184e50001025600184e30001024600484e10015023600484dd0015022600484db0015021e00484d90015021600484d50015020e26880088103133c004407f898e002203ec4c5001101ee25d800880f312e4004406f896e0022035c4610011019e22f800880cb1174004406386fa0022030c37b0011017e138800480bb09bc002405b84d6001202cc2690009015e132800480ab098c002405384620002028c22f0001013e1168000809b08a4004404b844e0022024c1030009011e0638000808b03140004043817e0002020c087000900fe0418004807b0204002402f80fe0012015c07d000900a60308000804f017c000402580b20012011c057000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x28320abc157140905460a88a04829b0534502415382a628120aac1551409134e10b8600838f071c50441c9839228220e2c1c5141108ae003822a8397072c50442e38d1e2812151c22913d9095e108854a845b0024269408f85c6023c5db8bad0bce2eba047c60b05462e6411682a31732182c047825717162dcc150858104820a6c1338597052e2c145178b06845b2e145c4822d04ad023e0478b708c63157c4cc86150e09053e0a78a048c5f26f437684f68c5b1da42af85ac8c57281c072818102f9188e61886b91865185e1c681f68c2700242694271940e1ac41384363940e0d8c28286b503fd184643888791431165e2cb8b1885470a8c5d043e787ce39da307c3e71ce9182e1518ba2848309045a245818b022d52304c1890d92281a302c935123917fe2ae85fa8bfb1a9450345fb8e7e1c222fcc937123e064c3fb45f79ca6250c72a42ad9a8e0ab46a445f199061d0c64245eb8e7a183438645e994121cf438680ff0e6917566cc88671b35174613f805905011736363819d03fe172e00281fc8b9332fc10d8cbc8b8b32446498c83190a31dc52f8c6e8b7721cc50c45b38e5a28222d1ca3f069916861438a2d0505167e16e84788b3b282c1bf859b94160b0c1aa82f682f705ec503450b9326263450c43df9292138c48b432790c6217c50c4323941a091c24183b4857b12b40e142af88760444201429f8caa19640fc421b84361e245044269836606c40fb4265940e18a426842638cce19a40fc4249941a0e2420583b48467082428542318cc619740fc422f9412188439e873082530f7c50440b7864e0c8c50b400b82521674117823104a62f7411982af053e002c124826304ca2ef45d68bbf04d202dc5b88baf0b362d0a05bcb4916ba02dc5b88baf0b662d4a05bcb6b16b22da45bf8b91016e2e9214fc29f16f20af405d8b8c855f0af405d82af17222e9c0058bbe8b3b04746034129983630642ce8c090252302a2cec25317b20bec1a182e9823a3012129c2e90b3a0a8c5d38253055e2e4a2cecbbb05462e845cc8bb9175e29245d642a384a62e3c5c6826904af08dc5ba4253846e0a7c5bd4237854616742cf825304ae165c11b459f84822d1a2cec58116ad165e58a852b162d165666580071999164e68280051a0d16466e9888f1ba916165068e49083e392a1f3c3e71419160e74982291d290ace74d80091d390abe14f8b7f056616041318b5a853f0abc2c18241053d160e2c08b588387070c504458196a201dc5a9457f975a2ebc2fb85f103fd15f66a08d551aae351c6a48d3b14de34ca2bdc1ff0af308740fe457784b208d22bac61f0d51150e00085428ae7202450c45718fe21fec28f854903fe200450c456d8ff61fd40b2854d8a3e07fa2a4c7ff0a75151e4ec892b1231151649b89251235150e11e82348a7f247455e89188a7b23ec47044b986be0d5425c85ac87d3389c1f48e288a7720140ff45398b16143c2854537903215542a545358b6e16b2299c0f100ee1ca40e145318b12162c0fc4397872e07e2297c55b042220642b184148a5b2664383450982c6057c2844107820603fc38340db81b607fc08381330e0d145e50386a70a0a036c0ff45099416141c56088448a0f20f45054505940e134408086a68a070ae415881fc8a03281c3c2862309a1074e50481cb038601c40fe81d3039e285a27fc07103f913f66418753190913ee6cc8d9b08ca21ec50544f98ee6078c1d744f792fa2b044c1427385a209ca0e6c1cd141113d6502811b08260542279c68b140913c62eb80df09df17840ff44ed850e009450683bd076a017402481fc89d7015c0fe44e9880e103c50b44e786ba0d7c2d744e581da070a271c7db0fba07e2270c39f073a07da208c4090822285a06fc5d701be174a26fc83f14151376241838908f1136e4968a0d048e09fa26cc5ef1431135e1b9831709ab21dc43e81fe89a31a8c50344cf941a0f8406b83b8899b19d433b85a68993320c0ed8c84898f282431489bd11ad131647b88f11431130673c84b11cf50f9e7388e7307ce266c50544bf8d562a1c35444bd8f6e237425dc8ef11ea286225cc55b141512de61b8c4c896b178c2f28448895f16e42e285ae8917189c24544ab95121772254c8471415129e50487850ad21bc41e6449387da285a245c9bd08e7236c55c88de88e3189446b446f8b6a170c2d5446b8b6a170c2d844699cba089472f44659b320cac6cd44639c4e38a447d88fd03fd1186327891a88bf35ac6c0445d9bc208846f1444d9cfa113222dc7371411114e3de88dc844f089c743444d844e3a12179c2f314150e9e3248625074d11264da89ab1431110e2ec8a870bb510fe4de862111ad10f64ef89b50f0627d2216c8dd11ae23dc4da8a188857195c4f1891c8847223c29483c6879b0f345044417890a285a20ac5890a950bce1798a6705e90ff635986aa87d71acc35b8a1887c7389c1f18e2887cf39c42448e72844f3a041138e8287cb18a446b43df8f0a0f321ecc8d702ca237a1ebc6f50de607e21e6c9bd0c521cb21ddc81f07750f2e4ee89f4878f174c54a85d48783193c49043bb903a07e20bec17d140d0ece07b810f03fd0ec63518aa50d490ebe2d48a950b4d0eb664181d119090de61bc8a0a874f085c37386070c010e96373899912fd0e5e50386250d450e5610b86070caa) (ReplayFast.packedGroup 6 0x282c2ae870901f618d222dc5650e7e116c55186508f270694065454b8ac6152a3c8ca0b141a091c1da83bd009216720e6ca09039628ec0e646178716185a3c7c4a50f1b26f450447898396070c01581fc8427084c1118a168eef08ec31b476b84ba18da3b2c0d702a906be0d781ad03ed1d8e01687568ebf08fc31b475d830206141bf475b847a07dc0688391035a0e6e074863287330e6c1cc81f6829b0534529814e8eb306040c281fc8eaf091c20e827e8eab0e443a7c48308f112262448a0c8e6f282407281d5038d051e0a388d68dab369c6d484651b1a35bc6bc46ab9c06387234ece031c2d0d1e6f98dc9068d1a6e6cf8db28d2f35d46c746959aea3622348cd4d1ac51a3e1368d368d1b348c69b45959a4634f22c9c5950b251a2e6448c9c8d133224651468788d231ca33ccc5d18e519d662e8c7886430c84626411d823a30a22e6cc0f1851172608e8c228b77303c61145978b2238b434e8e148b23164434e8e188b2316442cb869b1be916462c88e048b2f165c1a386971b95165e2c286951b6916162c186911b41160e1a2868f1b150d161a2868d1aed0d16178868b1ac90bc614d86891a9d0a6e13685c91a7109b6136829b05e20d14677426d84da349214dc58105361a1c65a4581898619e464f44c3896619d464544b388d216ec63a446988d2165c62f446986421614627432185da0c8461c42ed823a0bb4612411d859e047460844578572200c40682b10af5105635f81950b99084640f855304221ba42b5841486ef279436a42c186ee0b02036c37700d90fe622b83f88077115c01d43f789660fda1fac4c307e90afe26182be846f08dc3554267846e2e74133858317690b3e11b82cf0b022e7a1f3c46907cd1a8e35183e68d4f11a435347358d461a9a399ce251c711cc67118e388e5f389471b472d9c4638da395cdfb1c211ca66fd8e0e8e4f36fc1a547259b2e36b2391cd951b591c866cb8daa8e3f36546d5471d9ad6360a38bcd6d1b011c366a28d588df735146ad46f9867a34ba135cca904d51bce655826a8ddf320464a46e398fe3252370cc81192d1b2e62a8c688d73315c635400b80163112356c00b18851aae5ce82ce846f1aac11b8b768d572dcc5c542b39d160aca1a1ce8905650bee7458e8e85d33a24747408f811e30b214bc08f1855002e047800b185d094e14b8c12811f1aac174834305f6023c1298bda8d570a5c60b46a9852e3052159ce8d0565089e73f822687cf39bc1f346a79cda0f9a307ce6b0c1d1a96734860e88d3391c23446a39c8a11a22b9ce430ae51a8672085728ae338fc2b8469f9c7a15c234ece010b231a6c6f8434b9ba20d2a1a4cdcf069111766e6845d0b22376a22ec45d1bd11a6e34b869b1b8e16446eb469b88ba379234bcdb10d2b3674348cd870d1f35cc346cd610d17352c344cd350b9309b4690433d99ea0cf2198ccf306610be667882f88b2733b4178426d868a17242c98ceb04da33ea2c9c5931a1117266898d1484d732ec13542d599720b52150ccb705411656659829a868b1a1c1a285951962172466045958b2a333a343cc9b0cf3321c33acc710b77316c2cbcc4b0b0b30d4190cc2105db047460642cf9766099a08ec583023a0c841768bd317620b3a08ec11d17fd160e5cd858196e62e1a120cb0704810d3e582824085670d3c15985831d310ace1598ea0869f0d3c2c085831d2d16061598e9e88d311a472d85851ca111a62348e648ae715cc72c85851c9d15ce2348e628ae315c472b85851c9915c62348e6086970d2c2c88dde869711746f64349869216446ee434988ba37aa1a3c3470b2237621a3c45d1bcd0cf619e834704da340a1a3c5931a210cf66898d1c86630cc419e826d1a010cf62c98d0e8663344c68d42f985f20cc41368cfe8663164c68642f99a263462178c2f105f209b467e42f98b26342a178cd131a2d09ae13582f10b923322178c59519ad0b561a582d50b92331a16ac59519a90a861a482a10b923312150c59519a50a6e1a3829b0b92330a14dc59519a10a5e14b833d011e2f5c17c4297823a300a133c26706620bc416a8bd484cf0474600424185421604120829b04ce0a5c2cb45399b8a0d7c6e144eb8e761cfc3a0873d0ae21edc0ff851f0fea15242b9423580020a1c01284eb0469048e14f84e303f2149429c40cb842e048c07480ca8aa336646cd84fb0b7514f63db853c8a9708442a8854a8aeb281c35885748ce708a44ec89ec8aef00042bb466f842e0e1c06880ca844308846b78d71104e21fc44e4537842214da336c2110b1214da335c2090a71197e000823d070a08d21e5c22110e22272004c009079519761088414887b002421e44cb924a24d448d424d84ba097c126426f84de28121b4c21706d1103e18f8a3706310f862d58a8d0b610ee63868a8f0e1504261ad8229081e132a02cca0d00b201741dc40e7843e0f84073818101ae042232dc78b0012254444689f48cb31a9c50346558e6a2822329c731141119463998a088c931cbc5044647800e1e62322c6a9140d190e3558a068c831a4450242ef85de282a31fc0010f4918f611289608c7708a42654587843a161a31cc841141518de00082348c6b210c5054541800615021dac3b5141918ce10b80ca85ef0bdc50542f585ea282a305c21f0c8d0ef61de8a0c8c030ee450643b7876e))) (q (q (ReplayFast.packedGroup 6 0x36450646df9a66354c68f868c83571b7c0d58a0890d3281c3be8868880b10142134951986230cc0ca819d03f913be2ef84ee929f091c205827e928b175c54885da80bf017c0fe47a38f021e8a4a1c58f0b5924f610f81fe914b282c4cc88a49277282c254863890cf28342fb886690f717dc29c8def1aae35a46a8887a8fc317dc29c8def0fc11f562fb87d48d4717dc35145918a7237bc12087eb04b61642393c5390e4d0d1e6f78539068d1a7e2fb869e88bb14e422e46a984b61aa22c9c7eb0b2509b612d87eb048209b469e42f98fd60be2261c25b0482130c65143318fd60cc237cc7eb0df10a5e12d829684a7096c129411d8482096c08e408f84b6023a1a2c2410fd6096c1a28d888537096c3f5824105351a3e120825b0fd61a3a343c25b04821a1a259c25b048212ca2c1c2410fd6096c2c142f18482096c3f582f11ac51726120825b0b91160612d82410b0124ce120825b09863272190c25b04820c82176c25b04820bb2167c25b04820b3a05dc25b048202ea234c25b048211a463c46cb80161b2a35cc00b0d711cd62fb873487cf17dc1f346a78bee1a9a2b9c5f70ae51a862fb86a08e5737bc39547299bde1ca21a4c53906910d2e29c8dc1069524c66f78df6925f37bc6fc492d81da18ca477c76911dd04960a7802302a90486090812503ed24a6505824706aa0b0c1774927813a027c30b458b8b16198c119412d825604b40fb49238cca0f7a48cc6e50dba282410a81fa921b281420e814f006600d41d748f58a1e1444502840d11e9242e2e28c5918c12416057851d09e124063a8874d03fd23d608d814e91df1e04330876091db220415148eb902e20640fc405b865e016c0fe48e994160b0c1bf82f291cf351c22b8d4891cb14a44a687f0865f0cbc19b8a1691ab28244de86290ca90c0617f8301038523465d785e7175923362c78b70908b282c6b884651089232e09388c9842a07ea154c24104b60bb425b83210c46307a153c2a70552285a463c0ef02f522fe019841d02b11b3e61888370d9e2812375c2270d4a113446346498c922ab42d942378efe1bac11b46ad8e7e1594329400b84b61ab44648c1d069e22fc00548c9852e002a1a7c8371811096e5068bcf17a2096c06c8a04848323241208515069d2326502834f006a0902463ce91056522fe129808e917b046c45dc433080522e63118c0a8ecb06043b248b780ee15bc18c48b5937a261a459c5230465224644888de872b07e43138394916326fc4c048af8ac2157c17a48ad8bc2034c2d748ab951616aa328ca090aca1942454c5e30bca2862453c5df0aca1772452ca0b0496157c26f44a9951a12a2451c93f137a1edc47081750ff522862b0855f05e5227e0b981690c7122760ff851f09e1226e50389490a5208c428b48998bbe15942ec4897886a100a436ca09137a24fc310886d11bd220e2b4865c902b0dac4a4881a8f8b178c3b785b08c3707e430d88d7121620522e1c9490a521fc2237c5b50b861f14237461983f208c430c8814821f1c1408787088f931dc43e4436586ca220c50548958a3e224e2b783c687630ec4503489182ca235a24ac495110b11ec23c45a386d6168a43dcd670fc335fc6c887e090eb28244de87a490df128c23c486d826e1952435c6b103fd21a6359865890cf388439987d510b738cc71a83e31c26386a42cc7a70c7d215e15c827c90a315a4118418f9862063c619484d8c46307c2dd44198832211a2aec73f0aba15b2423c4870c7521166bc88439b1a368a2b6c70715321c22133c56d0c7908de2b485b2817708dc05d82669083349c69d46cd98621b34619483f8c1a0a463b88290907b244c4bf48379862062461948359b320cec6cd48338fd213ca418ca070c3e237c09a8642905f381c70d44d585d20d0a062ca0704ca18a406240fb98621b1c61940f39b3213546cd40dd81e6037431a40f581f603d431a4445888a281a416c1a5034e07da414c7f5156e1fda413c103026e23721eecc310d7e30ca1edc3dd07b52096641874d1909031606286428fc31c9436a87271b761ca41a487e0904701dc18a47f98e761fe240dc88f0a521fd23d2ca090e7a1e9240ac1f90c06134a402c1ff06e61ffe3da885c8ff31d0450c47ed9b22369a3f5cce7049633a2032c065142d1fa6492892b14311f863968df90faa1f7e70587d99c3e38ca3ebc7c1127e1fea3eac7350d42089c35282e9089a0d0a1edc3db142d1f4e39f81fe8fa31cfc2c347cf98c231da290c52112921fda3e6c52112921fd23e5c55704ad194639f86508f93183438247c7800207e23e2ca8b0b5d1876504861d0e7a19523dcc137020a19523d8c40d055d109e21384028f5f1c2438287ad8bc20eca3d5c55f0ee216a2325c76d0c951d4e07888d6891326a42448a0a8e93202c4038a1888b7116c50444b986ba177c25c453b8a761d343a887aa8a771d243a887530e9a14ec50c47ab901207fa3d4c413006609fa3d2c6210ca91e8e3b3864b8c961d820a8ca0502a2292c0ab43259416091419282f68c8f04ac09682728a6b155429a865c822f045c0fb407580ee01d42e945178fe21fd40b0851681f303e407d864684bf18dc2bb825f0fe10e1e1c3838503ed1e861408a650509071e03881c68f3f087c1bf479d81c603dc2ec479b8ab6177c2d647998ece1e5e32b87608f2b) (ReplayFast.packedGroup 6 0x2af41a64249932a387a08fca0d048e092208bc11f022d2b563458592959f28341238ace95a7145401a8a0495a3081420c4acf89060ef2566c0350b512b2e123828695931a5434d4a3b8a4e1fda18ec31d14760c7a46dc16102ea236a0e3c4a5038d2b1e64181d519092b160ec8c59190a31844d04abf82c605dc46d4abd911e0dac4a687b711b605d43f94abb919a2e6446882ec859f23341674ab998c631dc52e415f82be05bc46d4ab792a634fa55ac55f0a0d2ace0fb8ab180e60c52167c8d1059d2ab62b7885c9557199c2694aa791ba2aec46f4aa58b5e16b44e180350eea053a4f9c35313e529e619a887714f12a866a385031a912a7e6aa857d1a8e352452f8d271006185454ec2a1191a328254dcd4712b63522538c31514e20c5a53dca7b12f92a6614a8282952f16543774a958f7a29fa547c62911c52a2e1aa8756942717ec5094a8581a20ed201fc2ef007e0bda541c6bf0bf92a06505855f14f903b6076866e854324bc1504593925e164a16ac92f05a91bce49786f284d724bc135429b925e0a6a347c92f0d1d0bc649782f094ff26f44fb4a7d9416266426f4a7b955e261253cc93d03f929de53b89010e7a073253bc1ff12021cfc0e64a7584a218da539c9490462248248fc93f123d29be30b840b080529b64ec89dd115129ae19e88671c0e37fa534c55f13c91206240863a8c9328243c286290aca19224d4c7c304b22392014c9491351009e0138029062900be18f802f0629299e139876b03ed29964de862711211f7e4cc881113011c5e6938d410afa1bec6b487171afa1c7c6c887291b4e1cb44ef87df0fa9298e2c687690ec129862f88c908da330c43688c3294bf351c4068d4894bb323c62c867894b70f147094a579c6237fc34e4a559c4e38a447e889e94a703641da45578aae1ba43824a4f800a07fa3d1c6e50f45012602483bc949b26644c38a498dce1ba40fc4a478dba22d2522c93f07f62472520c4890906260a20fc41f141917ce4498a850f3517b62f685f308c526ce50489b30e82194a497ccaf0eea32b2047c92f011e28fc613408f811e30fa51fcc311866307c52d8c1c947b357c16b8d5c913f389c44f8e2894730ef41db8a4b01b228143b88704946f1b944cc855f01b21da43824a358912119c4c14a2f847a09fa516c1870306285a515c55504ad28a650c8741133e1c22513c91f154e245a512c9990dba15b2511c355048e00924f2c9990ee21b9c4f246838d021a0c3824a2184d2272c3194a1f85860dac4f84a1d981617345028c3b187a20dc60e85ba9437281c10d85290cb128561af86348bff17fc509c10f03fd10262048426942328244de86dd0f4a1f4c32a4a0f940e08c42684a03940e14a44eb479793c61dfc2c687969403278c131877f13ff16343b049fd9b4636942ea8d850d2927ee4a483c093f32504435864f0d5d27de314894111ad27d601a8232853f026414f464d89c619324f9c35b142d27c61aa834c93af281c3c282649127156c2ef85ae8cd72224449429f853e19aa377cd51055a1b7a370c6ef0dc2320c6428c7b18de297c636472b801e0054139825906d60c52393cb99119a02ea1a5c7270e550be61a5872a85430a8417c4297852e30fa497c08f18811cae497872a867b24bc706433186621fac19e8d30931f0cc46964953866234aa1a4cdbd0691251e04e89d68d83119450580f30d8a1b042a8444592a61112054c0a909c6092c31f48ef8b1a23ba022c811131d00264a380088087011402147658eca2812356c6ad14112416056890490370dac40d49ef8816107420f8a050cae14fa1c2c38504ba1d7a246c48909190e5605483949337148c4cd495b9006140c406893c913f0fc44ad4237846e2822254c169141605cc254889e88330d8420c49ed870a0b4412e854280d3158403446cf8d9e30ca2e6c6a90b9919263248a0893d726ec4c249e980ce285a4f3c6e512fd2796303870493c3027c41649df9b760d224edc52909a1141650389410a091086210863a916320444cc86dd1161275e04f81f693ab145413f45118b16144413f49d389de16ba2c5c5230b1527461538286939f03c4145c93f05150a8e4d182a290df06a4437498f93321b744c749cd872a07e24e5c38f072207da4dfc74f0eaa0e3c0fb49a7934e1c121cac0a5012e1b641ca47298e4e1ca24dcc9b9137e285a4e4c2ed064212dc41b8c1c9263368c22ec9311b6e11724e1c5ad150a16ba435c6b510d527063bf8760937f351c15b8d489373352415a8d469363351c5378d488d371a6c1a349af8a521fd20abca0502ae28c40aa4275927e09d208cc115023207da4d6c941135308c448b49a7955a1c0a4d2ca0918da17c44d0cc7719191f7e49787de80131e2c004499d89920eb450b45c5992617146368c7689bb0b1c25284dc8c9b149c326850f0465266e326866a89cb282425684e48927389c71483e90925185664189011909036606c86151409256e1f781fd11f6256a4cbcda71c6636ec70f8349132b24bc70549938ea618ca4c7c9bf130d263618d8a690631262607481c291b7238455088da92cf1da42af85a88ecf2814209876692c31b944cc898692bf000c19a81fc8ecf00cc0a740d581aa034450287670dca25764cc870492b7000c0ff49598f7e18fa4abc94d0515010e02180cb0f192556502815301b3)) (q (ReplayFast.packedGroup 6 0x26f43c48a07094e18a43c28891142214740628a0f1226205c45a4789805a10041078b128c57085c312892f128d14ae0408083069a07ec1b2877516061ebc55242b98eea2c0c552816b0f5d0ade2af80630e2e11ec01a8225050e2c64273877309690ad6551842908722b7c58e421388020fec1ff802d02122b34551827709ba12941e1855f1332027c049858f127e1b9c4bd89730dd22c5c36e855f13320fec200893f139222cc13a88890f8203c43eb87f111ca2384295851f020a2cb45048a0705620ae415b82b5042618ac3c44b2d86e628541434b1789c62c4c503815f0a5202e44a380d10a2a18cc59080f101c2020446b834d0f861ef450a831f005e29240918231066a07f42938153033a191205cca070a521ba437384e307fe0fec200893f000218dc12f8a4904621f0c12685050b1614444f488d7020a02e41b2845701ae2a92589c42908722c8213bc409086e09dc2cf4ad7875e281c3ba8918916708444dd858f07fe0fec200893f055e102421b8a071166251c068863301e2235c3df8a490a22162c4f9820111e922ce0008637149208c414680b911652b3624b888493931b9c10884e287870f0c0d5855f08ee06c40d48a0913910f0e04f809d07fe0fec2008a6701a219bc1e186009547080410681fa8d4b387c35245058b7e13bc2e0850494d723cc47c8a1894af2c4c0fc4a3d81b205524f4c7f715121fea4e4c4350866026c06d8946841f080410781fa925f235c3e186368db71b6c4414909846220c2466c80303fd04261028108917f351c6a488e70e921cf44cf870690f71a6c120886788ca35ba3f5c7c311ba2a8c12646a59c121ea442d85730d4e1a94113844d09a9036e1ff86370f86163c49f8a070f0a14a4453876b140618a448a85fd0fee27dc46e817512c6036a293c52713e91f864798600821311fc08447a99c26386c52b478f8d4a11323b3c0d1128d1c5e23d859f93e60a1a23dc06708f5018e13f828300c627a228ac55f00d6019c1438b1906ca1dd40acc8bf02aa056428a87aa88f727cc50b8061069909de21b82a684cf11ec23f8a16805b16340f2855f0ed21b944cc89e307fe0fec49f83b9021e1c1458c87a915fa00b44f287990f0216dc50385370876138c58b402d81ee05043b486e513c628dc1fd840102aa04940168819102e098c0f5876114021e043d681ef140e00140ad876503fa19940e6402d88020fec51b87690abe1c5c440887f029e09dc01681550dca26644f183ff0b3e278c1fd8401127e24544848661107a261c50382d308761d940c4834d08ae223c13384488b3f1d843f08439130e25fc3c7871305a628241a6879303520d9c2cf88850ecd1f864778a068ecf11fc5164717829e1d9c56640278c6e009c0fb468f945a281a2c2cad7119a2e145cc88d10d1d130651e84c10e2d0d1e2608a6a84b72b5c46689c8848328f44668ad7125e0d1c3f5824104b616146d947d58982219a2fbca3d098221ea154cad7119a0aa22cbc4c10fc1164626087d48ae32b5c4668a3d125e164229cca3d15ae233449785f704b637bc29c87eb0482165c2b84691947a1a42136cad7119a24bc13644c3919a2b5c261471d947a1c7222fca3d08bd0476466811c868b28f44668ad7125e0d1214dc8cd15ae0a6a595c8cd15ae1a3a343c8cd15ae1a1a259c8cd15ae12ca2c1ca3d15ae2334497858285e3233451e8ad705e1172646685c88b03233456b85809267233456b89328643233456b832085db233417640bb919a02ea25bcad7096d11a656b88cd08d11b2e56b86ca80172b5c0058c5518d5089e2608226889b13042264b29947a359a593cad718a52c9656b8c50964728f46b44b2193e6285c1b3834c963f01740fe83f3043a230c47e88fb15de07fa58eca1713e60d9c13f802d04e60d3258dc9bb130a12241da4b05960a0a1a58cc28706ca1ea45668282962f2bfc2de85c1162a05841be4afd8ed218b457e83e0962b16f42e087f08bb312ac2ec4b138c4e235a588c8890a4a1fc2587c4eb0f6e2a2444387f710021fe2586c7c111c12c2e2448704961305ac5704b078a46283a521ca4306992c161b28acc876705ac1d94b0381b2266438249d193e62742580c20113e51f4e39e87d295ff157c3b4858d09de16c43168afd95a62bee1b2827e94a7034431943b98e120ee42448a5281ff040c381813101fe2a9a57cc4a902d6206c1b2834c95ef03643824af59112170a579c0e10c652bc630f810311ba04c43814aef852a20342904103820604dc46e40658c020194037c3b500de18023d4c35d0f511bae56b8a3d119a0a6c3488ae305e1145e26086a70dd5037e29480df0a2d2bb656b88cd0b9212dc1a7832095d7281c29489490cb11a2634482a095d32814068841d029d0dd61ba822c95cf282407781cc95cb107413e4ae3936234ca260c4c11cf2271c73d44c18982282235ccad718a61ae22e2cc7d0b891bfe4f189828ccb1d0c0ec8a0887671bfc31685a901920eca089c6650226281a570c70507661c2205cc0bf017227d420e828295bf03441cd4ad7988e06ac624490b941231bc63d890a956b282c1a6835f15692afe440887f0975057e56f82d715ae282c55e8abf02be0d341af8ab495bf2b5c55f815f12752b763db8a3a95b70e3c4a3428f851e0a1a55ec52915792b660af8abf0c722b5e1aa82c30a52) (ReplayFast.packedGroup 6 0x163c06d83ff07f6100449f8337037a016406c80d101ae251c00081bf1222276448983d504e618dc3e189e903b61f0c4f48a090abe2664258896b010a1c1450387750ede26a40fd88871436067c22441db9302093446b8a49020a14944fa8212837f00b402c80d1128e000406b80d9037a036c4cc83371412157c04f858f07fe0fec49f897f074a26143748a4909c614944f682730c6e097c3e1888713d206fc3ba87730ede232c2248a07032629ca0dfcb190e06040c22b4059837a036c4cc83371412157c016809f013a024c2c783ff07f6100449f83d5037e06f406d8999066e28242af802d013e024c2c783ff07f6100449f84b100b22444489896b010a281c29481db04e60d0431980f101c2134410d81fb0eea043c58c827f08ae00d41be85c107c1076e0de802d127e10041fd83ff1332157c06d8337141212c402c891112d6021450385291226024c2c7828d128e18cc07880e109a2086c0fd8775021e281c29483fb080224fc58c845710360df40ed834c837f26044c286e71222244c0df86330f2603c4503889111ae237c29487bd0c8a292409a851109de0d94552428d940e14a448989110abe26642c783ff07f6100449f825f111e0d340edc365140e0d545528af90a0902165048aa3013e163c2148439042a232c56f8775040a251c13983b9021e18dc3e189e9163a2c640ed845701ca072a02cc40107fe00b404e809f07aa06f406d8999066e28242af858f07f624fc4bf83a50dd2138c0df86330f2603845038515076a1804037805905860d041438025163e0fd41fb848f08aa112c042848c80b3100401681bd1332036c4bf83ff066e28242af83a5037e1e4c31980e101e2027404f83d51546016450385291332036c4bf86e9074a138c2c783ff07f6100449f821b0106077c33d8a0f0bfa05543de86bf13d2115c1da806f050e01f415b405983f61dd4102899901b6157c049858f07fe0fec200851516320ed4300806f00b20adc040834d06ca0d54552816b091a13bc24888fd07f20fca0dfc6e909c610041ff809f1546024c2c783fb127e251c13980010c6e07e43e1852513d2097c447834d06ca0d541ad8353154a12a40df843900c906fe50382310a0906f606d8999066e282411480d1080200b455183ff07f60abc5038437117610242af809f0b1e036c3df81bd03f61dd4102828d04e618cc07081be851b00b420081bd03f608143ba80db07fe10241fd88bb086e0abc5038aa30f7e0dac2af89990126163c49f8577069a251c1b28633128603c4070846b09620a32235c15f11be13bc47e8600866f1b744de89808453027c1ff894704e615da0dfc28d093609da0dec229122627644ee8911005a036c1ff840108120fec45d8437055e281c55187bf06d6157c4cc809f0126163c49f821b03be11bc13982c30682085c319851101e206f407081bf09a2190c28e8337130220c446b8a490f86050c235446f84360dac45d82af0126163c2bb8477128e18cc07881bd037e190c18a87c311ae23740cd84b488d7135c49d433792d626ac2af827f0fc200d40fc87c50cda11ac237877110fe05543048448845300b406d83ff080210241fd88bb086e0abc5038aa30f7e157c4cc809f0b1e2614258822903f61dd4102833704e618cc070828c866f00b4200822903f61dd44cc80db130a12c41ff840907f622ec21b82af140e2a8c3df855f0b1e15dc4a3863301c2148a146c36b163209dc1a8828d066e01c418b452386d62c641a8828d005d08a64cc80db130a26d44d584b112fe1ba41d2802d07fe100420483fb117610dc1578a0715461efc1b5809f0126163c49f821b03be22cc13982c3068218cc07881bd01c2148c49f864f046208a40a7452389a2148c3f081f8916700b4258836b08022a8c1ff83fb086e10242af8999013e15dc4598947051a18cc0de898d050e0d941aa88b48fc309fc114c55f13320a1c1a88035051a1f1418b833b065e18d449d822910fe050c50c87e111b922d64f983390c6922ce0138315037a18ca3dfc99907fe0fec200893f163626ec48889810f7e292428889f300dd1efe00087bf1326251a3ebc52511ea08ca3d7c7c314ad1e2640b881905ae0ffc1fd8401127e0abc2bb8a07128e085c31988eb01e22c1a33dca070c9e0f0433d8aea8a570d540b543d587aa19bc5334477954a0d94147c28f06990f0e31381070a6207e427781098a4a251206dc3c3021206a450489bd0abe266423b81b103560ffc1fd8401127e163c0f0809b013e251c00086370aee1f0c12680db087e235c313852b1032138c09189e90eca05d422b84ef05060894143452b87f6100449f88b50db6244448981f9024627a429289f50eca084a112c03509cd084e22b828282130b4c1ff8495078624fc08489990f1200b41e1855f1332042449f840107f60ffc2c78acd1546084c15a8a07044a206440b8971046218ac27181f90b16149c288850d00c6020c0fd87751606043c25c81ff0a7a1802112c40107f60ffc016858f012604242af8acd056a281c10984dd1546266449f8225042610041fd83ff005a04245668aa309ba157c4cc80930b1e24444c382b70102020c1a681fb06ca0ae2112caf9044a2a8c2af89990a560ada112c9870a56157c4cc83fb0802018c38b847b006a089428a828709ce29b406c84ef0e961c1a3c4ca090dba)))) (q (q (ReplayFast.packedGroup 6 0x366a132c4b71172096a12fc899113908a66cc8d9b106a257c07941e78aaa220a0edc77503f506fe3de863e82cb05944f441bd8d7e1b1c0ff41b7816602c427785dd151222620cdc7bd0461066654985dc82f3320c646415589de16b2099c9c504e904a6271852681c32a940b584ee81b708740ff408589c627a203cc7b712fe24444f4406f82661c0a02cc3e115a6010e57d85ac805b0ffc1fd893f0b1e024c4cc855f00b20b5c0378043122227744ec891312d225d40168079013e024c2c783ff07f6100449f82af06d615dc503834d128e20b41b280d1141204a455287850b6a099203cc07901b203444a387050e0e18dc3b787c3049a27a4081819902ea06dc2778a190e9221fc06d828280f307844ba8969122627644ee8911102e206416b855f1332027c2c783ff07f6100449f87d711d6085c3158947140e18dc3e18251049a235c4f4861b033203f405c87050e0e1d94092876f036e07f403c8a18805b0164037804312ea25a44ec89dd12220b5c2af8999005a026c2c783ff080224fc070808501b203444a387050e0e18dc3ba876f0f8609340fd89e9020606640db821b143215240bc879c810b038402c806f008625d44b4891312220b5c2af89990b1e0ffc1fd893f02aa038402c806f008625d44b489131222205c40c82d70abe2664016809f0126163c1ff83fb080224fc04288171032085c31988eb0246056c29289f502a502164a386370f86093446b89e902ea04142778aa506ca0d34447830904be02142928a5682ab281c31588eb0fae162c28887750a1a12e408781bd15ba07fa06dc0350b5d01e610e854880df0164408881710320b5c04f809d0b1e0ffc1fd8401086a10c45338a07042e034411888eb09c61f5c2938511040a08040f08063067e0d4c1ed866f09320efc1e88079063d010e02c82d70abe266404f80930b1e036c1ff83fb127e010c0d581e703c213dc4de89ab136a282441685770ed618dc3e1806f13d2055406c87050e0e1dcc3b781030e920a1c1418365006a22b42d7889303b607fa0aac09f0abe016440c88170086036c0d584f7137a282416b83ff105a15dc05c858f012626644d589b5127e18dc3e181e703c201bc4f4825109620fec2008515029e066c21c8a09024a053c0aa876503fa00d40c1815b043a01c43e281bd038a1dcc0df419b806a281c3e28a731352064c27c819a83b72004454419b910e286205cc9e5024501be0168c9901361c9c354808f0d722c9c62c8c650dc209ac02c881105ae0ffc31b82510f861dac70985771a6626f450484b118de26d44d58d851b5e20642af899911a22e640498b8501b6399c1fd893f122a138c5348d1f1816287437c825b164a2ae44858ca1194a0a8416a898f1a4e34fc2be8d3b0df62c8c38e819b01b2035c383836909a6040c5038c1f01e223144738429087220dc7148d5112662ca42c98d7f0d1a364434887250daa35ec4ef8d8d05f21cb4037835506a60d6c6b7899d0482160c6d280b880df18dc1a68235061601ba0cdc0591032138c53487dd122a204440b82d70126163c1ff83fb080224fc0928155033629a40aa8a090abe26640ad8759043a01c40e2866500820ee4383831b0ee6180c07e888f03b6237430087f311f615320cdca070a52189430c88dd0c8a180447d86c7032a15ea05cc45d067a1a92037c6650389010e02c88171032157c4cc809f013a024c2c780db07fe0fec200893f07aa038402180e108020ffc016809d013e01641ea881710320b5c2af89990126163c06d83fb127e18dc3e180b909ee26f44d589b5141212c414680db005a024c2af80591032205c20083ff013a027c1ea80e1017213dc4de8a0905ae18dc3e1899907f624fc48a890709c6066c46582291196081403782b48337281c31289b51356281c294858f09a2191446e821b0efa066c0fd8775163223b42248749110e1fca146c9e9010a281c1188a730b86064c4478887069a0d9414680d904ee1c12146c3fb08022a9428288a910061dcc58c4043928e085c068863311d6138c078852500860ffc1fd8401127e1b744b78a091122237c3c98a07046214443228365026a0a32021c4f70086281c50782310a22162c29387d70c8a0d9406682b706aa1d5a15bc775154a2b842848b14851b13bc55242778ee61dbc50c42298eea2bda05cc2d707fe18dc3e1858f080224fc373896f1492138c12688d70a4a097c4f48175020a223c277834d06ca250c3ba89190171038602c881105ae157c016858f07fe0fec20082af06d615dc503834d128e0344319878904361e140fd8a0906b61dd410080e104ee126c29140599332036c02c81ab1302157c04f809d0126163c1ff83fb127e0cdc4d589b512fe282448889d9105a0694139822914ce18dc3e189e9051a036438287070ede040c3a4828706ca0d544568212851b163c049899900b206ac06d8981135626d419b8a09034a08a449f897f1222027c41683ff04e618dc3e189e904a2000425889d9107a07840f383fb08020a343eb81da842705ac07a81fe83b710e42148a090abe076c21c84291412157c4cc852f0cda01dc0de87710ede1d9409281550e9207f40c1815b050e27cc0eb81c483b707e45348765024a053c0aa81fd006a060c0ad80710f8a07140dfc74903ae167a0dec10f1632115c00e895a80b32664016809f013a) (q (ReplayFast.packedGroup 6 0x2ca46a38d491106200c15885930b7e1ad434546879a76347c6058253011e1ae45938c650dc209ac37c8c7b1922329416a89531a7e1bec38e8e13140a096c476867916521a2c6bf85970b2636447138e290d1a1c9436a83f111fa1ca434348ed9aa2351c6058a05110635442c98d490d16200c15888ec916706cc0d88269139622ca476c5bf096523667138e2911fa0fc447348cf9396150a466c3dd11cd232e6058a051106164c345867911a2096a462cd471a92297c46648b58f7a2392459c2cd0a55226607d84b69107347c54b48678a3e251242cc8f111510efe1df85a890671f0c53847a39c2614bc4ef8e271c520d1c1f888fd0f4520062af85e30ede016236fc727059e022c5c24175965226c436f4171983e05c460e416582ea05923f0cca505a91f6619d861a8957097c27784aa820700cc08147d798762c923e6c41f12391efe1b583d08ed71dac4a347b3822a03b23d3c27315651e8e114893085b70b6c558479d8a5e1e5e6a88b288f2b2664374897e8f1316ec25b464385a6168a26bc4d71c5113566998d1f1b0a1a2c2c986df165235e436a8d8d13be265470f8e330d420f9c11384d5089a183c34f8e2f1c36381c22e8da30c86124228acda70e52277c28a459f9b0a239c1148d550e3e2c8c3948d7d0e5a36442cf46c7896e318a35fc9f305091ad625b86788d4b36646cd88350c351a1e4ef88e70cf70d1c348849108b906de2b281b686730ce44f946778d3e1966307844c8c9b1a2c1a3859308ba1a3434884908c87302c5028d991b3620d4146887d12a2153434585930c831a3454d86908c6734a469d461b90fa29e21cbca0704620e5a2e1cc0b04a6023c35c8b27170a0b3c50e8b2518ce1b841358c630b8a329416a83311a3e254c6998d3f0df6384c71d8a951bfe31bc2e18ab90b011826161834c8b8734cc69f8d851816281468f8d270afa34ec591871d0b2e17dc5948d471a921b7c15888030b7e170a301c67915a917fe6c685dd9aa22ca46bc40dd8bbe03742ee45c38b86164a2f9ca950461012e041806b009627ca2e1c54d0d1516fe6188c3312a208740de45b598c626922cfc9970b2114be6c28d7f0a5d160e70384ff9b1a24c212ac31f0636095427f458199420a822bdc4b718c631da12cc2590629155601882ab050515365c28b9911a21a1a297cd910e4a1b54394851793be1cb44ca8e1f1c661a8428b452b84b218da142c28714620a12291c5810b25145639689950a231f642c844d787de0fc40fe4499901a1f32248cd7b1b1a27f44338da288671c243838775147906b60d68ade87ff188447e88d887f7266452343c19346267c50c435d93c626ec4b042bf8d1a1a42105c7bd13d1081e40189e882070d7413f40b981e22882051c99913cd02462718b1080f31e9c49d403999061994642402d805a163a01bc7710f921e540ff402d805a28143b88037086a281c1fd83ff01462a342198a6908aa0d944ea864f0a520fe404983e109de0a1c401893f078a1edc23780390fed00ee4f187a280731f6c5244037933200b4502877114d2028c1fd8365004a0a1c13f89d5151a0ffc49f8037133200b4502877101460fec1b289d5110221fc546864f07f2024c3e283e1078213bc56c8abd05ae0d3201bca070876024c1f08501006e278c32b86e50ec22b842e085bd08d500de01b89990ee2269c51286dd137a1eb429e846e806f282401b81ab03522b8440187b700f227a43ee88ea806f10ec502877100ce24fc465809f006e00e401d82bf041602e40028803057602240488206817326643b884ef15c218343748703020602e2247c7b70fe5100612085831b0a175434d43c1940a193c4d589b507810fce4d58984878328141f58832814700b4502877101450d8e4de8a56814726642af83630e0a123c0168a050c9e0fec1f985110802240c1fd893f0782028c33e85a8880328144cc855f0f920f6c24c43f3805a2814534848f11d614444cd4363805a28142478a6908aa23ac4cc864f07fe0fec200893f0922240c1b180a3112e0fca1b1c02d140a29a43748363091e11544758a4909c6157c32783fb127e0f0405185a909ae27542e1835502862a02248ca0507b609bc24c436387f610ec4cc855f005a2814534848f0c9e24fc288899b11d6024c2f984910a020d8c0ff8a870ae914464cc855f005a2814534848f0c9e0fec48383db04de028c24c85a90a1e23aa282cd470e923522280c5130bc20f8226bc5a900b219dc2e085bf0cb1124624885a889a71ecc42c44998abe028c2f987ab03fe124629589d4891f157c0168a0514d2123c50383fb07fe100444b802d140a24fc05183f2891f206440b88eb041202e21f9c9990abe1eac02c85130a1e27541aa816b07e62b843068a490e06040e3de8102891b1bb43cb40a386ba028c13f447788da0ed21b1c271140e07fc28e836288df0ef4300848915ed11ae3db88030fe5115604a864c881305a428343f9940a1ac4306864087ef13bc1f043f585820aea1f9c55f02d613ba1edca050d6a144c27940c98abe01642d480c90bfd0f5601a806284cb30741328a06805b00b450643d1911e281c11885290f0a108c280856509c6226a1dfc0c90b590ee6467864486df223c1b7825e84cb172413243698ae6145a19ac66503f90ade3a48225850e089414142b5906a07f4146cd99066a) (ReplayFast.packedGroup 6 0x1ef426989e91bfe165c7138e2911fa0fc447382291aa21c7c59487291afe36446d387a31b1a35e46b78355006a163a031cc830a76321201ac55f170a384c50288ad0c2a232c594852f1c4e38a423183f111fa224c22b803515c9015e7098e3b0e920ffc6a48dff0f39009e5028a0d083a040c05c896d05a6032450481a9094a2814506841d127e009c040836700ae0d7c1428025013a027c03389cb08f211fc133820d154604642a187c304a2235c07881d280af009c68f8c0b04a6023c35c8b2718b231943708c9904d61be40648a0505a6026c3938a1d164a242c65282d512a631bc5048c6118ee1fac52e8ca10542349c6a086fb0afa2c8c38e8a0d094a06a40bf8d6f1afa36146c88725133210742af802f1b5e38ec1b380811a3e326462c8727143a2c946308c770fd6297465082a11a4e34cc69d86790abe0b4c0d484a5140a1074709858f067e027404f827f050a272c569806708f216bc449847f04ce17846ff899d1546118c394810d0e5a307426a40279a3e302c129808f0d722c9c62c8c650dc2326413586f901922814169809b0e4e2874592890b194a0b544a98c6f1412318463b87eb14ba32841508d271a821bec2be8b230e3a283425281a902fe35bc6be8d851b221c9405c897912da27644ee8999083a157c0178daf127e38ec1a6858f013a027c1a9835f06b6285440089cb02d6015c086811503d2046450380270c561f0c12688d7036a041429984ef0cda0adc042405785a606a4252809f013a272c442858f0abe281420e89991c2637fc394805701060ae40fd4057940a2a8c20e8063092600c43968056817328144cc8a0d083a032450484a505a6157c01781a9127e02e41af887f11020d34142858f013a027c447808106ce019c40089cb08f2099c5518113021a046448e8917140e00042a187dd0a521f0c52687f30326112205cca0d140a032450484a5035205fc4cc82d30abe05c41b3816b010206a420e893f0b1e0cfc04e809f017209fc14289cb130e2b4c0338479075e16bc133877309de12d4551810711e204640f988dc82e3347c64c80c918de282462c8a0505a6026c3938a1d164a318463b87eb14ba32841508d271332283420e84a50abe00bc6998d3b1816094c04786b9164e3194370826b0df2242c65282d512a6350437d857d16461c7433c81a91b5e384c6c2893f1c760d342c78355142a20046b7816b1afa364439280b9130e08940618dff00061ca430a872d09aa30740868170844b347c6058253011e1ae45938c5918ca1b8464c826b0df2032450282d301361c9c50e8b251216329416a895318de28246308c770fd6297465082a11a4e350437d857d16461c741a683551ade35f46c28d910e4a06a42528a0d013a027c4e5855f133205ac20e858f100228540178d331a7619e46d78e13127e38ec4c38dff0e52030c3968057021a045408c8c1d004e135412880e083e71f0c2a1417f85a61d543a78ada8173027c04e86e90dce25cc27189170226190c00087bd128e235c06880b881c3320c64281d50669015e2af816b1ade027c2c78d1f193231643938a1d164a318463b87eb14ba32841508d271a6634ec33c8a05083a05c426a8c83190a20940ea866509de03840fe822501a2015c0134171983e30740b8816702da07ec219877514ee17844a140c3936a26ac2af8e271c52226447988fd118607cc44385e502fe0f2c35f81ff01861fca017c36b05322a6450f8555051e0c7c0178ad30b1e285430dc61b09cd22667138e2911f623cc47e84ef1432220e3b985ac8fd72e146058a051732234412d47af9412347c6058253011e2c9c6328c6f170a0b3c50e8b2518c231dc4858ca505aa254c5028b9911a215fc12d8ca10cf20a842cb8d271a811afe25a844910fe16ba321c6e9149200a405e8ad68c37178430d45f3821606b22cfc67914ba165e68f8ca1153e0a845918d270e3a165a264c03515150eb61d684c908da1afa2cbcd851b5e165c59488830b261a2c6418c85104a0754473859f0bee35bc69d8a1f1a65168e6378c8d14ba226430a457f98de302c5028c8d14ba20942bf825a895f320c642861503b207542e5446d990632140ec81d506a1032606489e307f5108619e8e1e87ff389c71488f9032228620acc55f0ed20dac50f85a3069a16640ac43d58ff2221c275415986be0eca064c3fb13320cdc16989d913ba1b74502893f0abe283436d804b019211b423a81b1012626f44a381590002150c3ee87ae8193281449f8999066e0b4c50683d51406043404e809f0b1e272c24a80c887ab28144cc86dd066e0fec02582d313b2277449f890f07aa11b423a81b1012605621eac55f13320cdc16986db140a17cc5038113013a027c2c789cb092a03220acc41d0abe26f436e89990b1e251c40085430f861fac51c83ff13d223ec47c84ef056d03261078093083a0b4c04d81590abe1b744cc835f06b60d540b580c90eea07ec10d8083042a21d412f84ab07aa12ba0acc285069a019c04083670e2e099c210404b883a157c1698643143e0a3c1af809d013e163c0b589cb1166032424a852b0eea251c08c81fb01a2012c0ac4421840a108233dcd47100e3522158cd3b1a3e384c1588e271c520fc447d88fd07de239c11485bf1aa21c7c25b8b290e5219e46bf868b1b22164c36a868d13be19ea158c5970bee))) (q (q (ReplayFast.packedGroup 6 0xcd43e08529111209d43f9861f0c4a236c277833e851f0b4c1b589f1051e222450a858f10a6110a1dbc10509dd0d6e271833486a726547038e1f1c3638cc71781d38d42074a19fc7db09c614c419dc56b08850cd63e08af485e3210c1a442c1943a2c9215dcd5316510ae63ac815280af00d46464027804e015c50689ed057206944a342b9804e281450689ed057204544a342b9940a015c0138a0d13da03b44a342b7940e307c41b86ea856312e40ff41b5943e35ba02bc1b500ae2822128c4ef0a6216ba112c56907a1022e39382cf01162e12106c0770845081e3c2842283e7103c18f88b7111e0f1a0f4c4b7000a2b144a841d387ce1a7c113860f05f611341594081810211ea0dac2d3004e0f141e48a05141a107430080d10ed505c60b88a0c82ff361411488e71b4e35444ef8b29132a35e42c187d482e30ef452583b682cb347c46882f082b3042c56f41418912120c58441318fa61c4c38888908227116c3d281fe820f266408388df026204dc2964103952208ba064c6ad03fd020e3ba812480af266419b40358be231ba017ce271c52118c1f883ef0af1009e049802713c626643728987136a26ac0518a050ed2157c16987090e0a043c0ac8a0d083a157c3b4893f0b1a01640a0802f06be2204142834d004a1d24033808106ce114457f8459000a0fd2017c55f0ed216a426483b2804f2814506841d02062814506841d00ae0d7c01786e90dce138c0138113021a0454503817e804f347c64c80c918de282462c8b85059e28745928c6118ee2814017809b0fd6297465082a11a4e1ba437384e3173206ac02b835f1816094c0478b2718ca242c65282d512a62664506841d0abe00d46998d3f153e2c8c35c86e104d61be437d80271cce36bc7098d85127e38ec13f828515a602142c7808312321dd402c85e10bbe118c6ff859e81871edc0b288e081071ba437384e311a238ec5038c1d0b1629243de8aef1bfe1854343402f80ae347c6058253011e2c9c62c8c65193203245c282cf143a2c944858ca505aa254c5028a091332283420e855f006a34cc01789d913ba31bc0138e67130226ac1af8d1f1816094c04786b9164e3194370826b0df234fc37d8b85059e28745928c6118ee2a7c591871d1b5e281420e8e131b0a38ec142858f013620043f587490cf229746a48ca10542349c69d8d51165235fc6c887250daa277c17c834708ba1244348868d0b261a2c6418c85104a1d440ec889f0b3e37fa02bca05019228244cc8a0d083a157c01a8d33005e277468f8c991816094c0478b2718b231945c282cf143a2c944858ca505aa254c0138c6f127e015c04180c30dd21b9c0b88113021a0454503817e82e3347c64c80c918de31645c282cf143a2c9449f89990abe28145048a0d083a00d40138c0b04a6023c5938c651216329416a8953005e34cc02b808313ba030c04d896b1cce1fac37481ab1332157c0b88daf193209fc569858f075e16bc44987750dee1784277891903f632142318a07183a086c2e1890882ff09fc05085270f8e251a061c9990abe05c47338a05083a3264061898082e31edc4f4817302d22122061cd1f1816094c04786b9164e316463286e104d61be45c282cf143a2c944858ca505aa254c6998d3f0df631bc6308c771412026c5cc87eb0afe19e44d58d331a7e157c7098e3b04fe2b4c2c785af1002179444c85971bfd02e65748946810b1edc10340839a3e302c129808f0d722c9c63286e104d61be469f86fb170a0b3c50e8b2518c231dc4ee855f1cce26647098e3b0fba1f6c13f8a4915a6163c04d89810b5e20043f589ab0bca19e452e88990b2e37fa02bcd1f1816094c04786b9164e316463286e1193209ac37c80c9170a0b3c50e8b251216329416a8953140a28244cc8a0d083a157c01a8d331a7e1bec6378c6118ee2a7c591871d005e27644ee80271cce36bc7098d85127e38ec1a9835b06aa35bc0b58d7d1b221c9405c809b17321fac55d857f0cf232841508d271a76015c0338083021a281c22784591bfe0b043d782b11c4e320c642861500ba14ec00182ba810706ac2af899902d632645048e13140a38ec5518dff0f5e389c714849311fa020c277808503f502e60138999130203245068e67127e38ec5028a09133210742af803506aa05ac50a8c6f18b2026c3f58679170a0b3c50e8b2518c231dc5cc857f1a3e302c129808f164e319464c890b194a0b544a98a091932163c6998d1f1816094c04786b9164e316463286e104d61be469f86fb140a107470988010186165c6ff40858eea250a02bc55f1a3e351c1418d5115a62ca41d786d50dee277c64282f90c9900d61b58299052a2a6450f8555050a2b4c50a8341063a163c19d861a805f347c64c80c91816094c0478b2718b231945c282cf143a2c944858ca505aa254c6378c6118ee157c0138e67140a36bc506841d0d721b8413586f91332282449f897f130a1e541d289ab136a12c4271809b123e1fac52e8ca10542349c2be8d4116461bec38e8035052a00bc1428340806b34cc69d8035110221fc1af855f050a09fc02b8ad30b1e1f1201acd1f19322e141678a1d164a318463b8a050356026c3f58a5d19420a846938d331a76302c129808f0d722c9c63286e104d61be46a086fb0afa2c8c38e8679122e044c5cc855f1b5e384c6c28e3b0c86) (ReplayFast.packedGroup 6 0x34a42be8d3b09ae0d1c68f868c8537355426b40c185360304169816505cd0a76102863a82cb2814506841d0706294408684770ed503065068a050536164417082e7021a00b4060842f088e0a741a6809f013a145a060ca09018237fc64c8a05106e302c36f85cd0fae28246368253011e319c63d8a610fc2316463089a50b02263c00586e1066234cc69f86fb0126026c3f5840f1a5215f426b8d3b11a22e646c28e3b0abe2e142f88e131b5e25ec4de8107028e307c2c28165057635ec22784d51b26117439286d51c0e1ca44ef8e1b132a387c399885b0d420f9c17486590d3e38bc3d48e271c520fc44738d1f0689145e45989cb041e12544f940c1901e204c4e287c114ae030458844cf8a9a0f662f88ad4868b0d1443d429b85ce145c40b8819046220446c28ac105f6282436e8e67137a13dc4898e3b1412326450288371816094c40b88190462307c61387d718da023c6338c7b14c21f8462c8c61134a16044c785f100161b8419888111b0a36bc68f809b1a4e024c5cc857d1a822e14468829b0df609b426b834685f7307c50486dd1cce0f644ec89dd1932281417388371816094c61387d7141231b40478c6718f629843f08c5918c226942c0898f00161b8419884411a6634fc37d84351c7628346ff86dd0be236bc20e809b01261fac2c2840f0abe34a42be8d3b09ae0aec26a8d910e4a1b5439489df132a1f541e483c51c0e133c300846f08ba03643b782fa87b326f44c141b59c2637fc5068c591b0a36bc64c8a05106e302c04d809317322e142af88d10a46041c694857d1a8209b426b83470f2e17dc59584d51c4e38a469981b507e2287c39283d88a2f145c5044591805a012a28bc8b10dba266441e8026868f37fc5068e13057613546c887250daa0d1a1ecc7291ade05fa062ca07141218a406285b30b221952173c51705ce24fc1ec414794121e14314814710a216ca1e6ca09137a281c31483cd11aa03142c8c0e30b210f6650489bd140e18a43c280c507b2284228bc517102e20641188a06888b02ac07942e785ce1b7450442e78a2e204440b82d7103211145038a0901361e143df82e68c571edc47145178a2e281c504809b0a59188616485788b23237c44887b903fd145e0168026868f1ca44ef8995068e387c22e8733089e164434888d91c65103e636851714110bee22788bf0d210b9e1e983cd079e208a106c2c305ce0c7c207820d06310ace17d82b28c371294166847888ef2834068847714a5186641a869a8c1f1f0444488e4806b1a2401a80908c071f0c427831e8be7368c1a44109821207e22e1c98f1a7d168e2af8769021d167e33a80568b2f18a4448459393762c32174c2e906850b6e4aa870483d3129416d417983d205e22c3c6bb0d7a28622c1c0bb0b7515fe6aa84c88af30d54521456b821a232229dc6d714c514be3cb82bb14be1a3430a8ad48a5b14a43c2866a8a2f31642f886028a2b364c6d341e998de28242d181e914b9144661881bd18650ece50586fd076512363b6848c86631bcc198426b84d60cc226cc6f30df10bee11382fa85d3089c17444d796461c7226acb231afd13265918d7c852f0a5c593408f811e2c9a16acca705a9131661e8b248963271c2588a08806f05ac01b41ad835a389a219c56d0865130e524861888ab025c22a41c7838e282214fc095053d12e610a8a1a8153029c05444b783562462248c3810222103444b42a38ee60a8a22dc3910be511462a986da870b107c52242c5858a0e12227c49110890ede1db8592889b29ac71441338c4e04ca211c03110ad0ffe499859287eb14341f043ad89ae389a1aec8f31c510b7e3948da70a2d0a8e44082a285bb0b7c16e402b838600ac0e542dd85ba272c2f9404b80960d7401342a1960a0a0a147cc8d0d1106b671484630bda23cc26c405780ae2ae2069c0d307c1024626182a0811b282431386d90ca5012e049804b004e26ec7338d1f140a0a3c0868c991c2617546058253011e2c9c35c893f1c762e141678a1d164a319c370826b0df2024410a8c590fbe22c44cc855f0356246437486e718de242c04d820f0eea081465287eb05aa2ae433c895319420a84693857d1a822c8c37d871d141a37fc1fa841d1b5e347c223842f13a20eb4046868b0926164c2ca86ef165235fc0d643f58f82222413a84e301fe1fc407880c30a3e13bc0ff83730ace29dc2c341ad8e4206d428a40918096009c4588a088097012c04940818f820242025ca05051e0434013893f009608540d481fb041e027404f858f0eea08142af8a0d083a272c0d6894705ba150c02c8acd0f861784040835f06aa266407f837881030a14040834c809728240138a0d0abe2714502893f0ade1b6c1fa8a0913321b7402541b59b2606d46bc43f58f8209d4444885d0c4e188427183730a3e1fc21e8c5670b0d0666277819909e10f2e3968510878f12dc33a43b798b224ca19fc9d91322261219aca490fbd0a3e49f8027140e0a3c4dd8a051332157c0af898513b2277404d8335143e0cfc14a8285142a214c42584430b1d0cfe2f184ef0bca187c2628aa6851f009c4dd8a07140a24fc4cc855f0136084419f897915b2283420e810709de0a3c1ad862504e90cfe108855f13320b4c4dd898702be1b9c1ad836b13e222241a6858f142a214c427844311c20edc46b43359376)) (q (ReplayFast.packedGroup 6 0x1bc502848d01aa093a037c9470c36122403780010cae1db428089e3091a29a4372846705460dd450481230f061de404a88191456152c29a842f0a6607fc43f893f0979093e1cd8a0880df2814306806f049d186e04f8a0503de0264246861b141110be47581f90d7e28aa04cc099085e28143b689e313321b942af80a30c0e1c1204cc42f140a027c04b80950132048a317c36b069908e611c8a74885f024c51b89e3013e07c40f7859903ca10743d489990b22281c317894704e61ed4000823d0a861f0c49f87dd07ae10bc3d888eb14d2168c3b48a630f462bf43b284570b8216f43f947a9813a027c0f881ef0dca1ec451b89e30f5207dc3d7853b14111ed604f82730942251a3d8c9e30cd2199c475899912fd18be4f1839b0c5e28223d7c39b0b22281a3d4c23d0e2600b453740cf819e2bca3d3c55f12851e9660f8a07170a2344576474387261d0a20acc331862320c64280390ea21052207c40f141114be69d87970a5e3522001c03900050b7e5058d7108ca0b7a295c9cb03ee0b34250c23d0a550dee250837a8f47157c150407380e603ba1b8c2cb0e9d000e2f886151412000c56381fc82fb086421b837082f7281c0bd8a3302f9036e36680db03151bb637689c08f3b09a423c47898c9e1e064a0891c8ed724fc271891a88c3107420f8461140901fe4cc855f0e110136026807b00fe285a3b1c1b114a51d0e20988ba8e7316140fb4727885210e450b451b83ee185c52942338a3608ca2c9c93f0b251c7636f88e68e2724fc48b4711937627ac557897c8a5f1e5c29788031a8d1c0622e84651b45158e2f6844c895b12b43d3443d929610f229ac8190a6910f6446843c8a9f281c21a88c685532b4c2d8422d86da08b212ac4a504a9028e47580a284af153c2b1825684cb0b3c132425b8552096c502431784c20c5a37ec35f06991be650a824b04fd1a7e50580ab01620dcc4088638852f0a5c618808f04a6302c6048a5918650a4e569829282530254094466580a619921d9c7010765051e554814681230c84048449f8dda2802190c321093d184e19086128b231b9434f4081812a02021fcc3f9140916362c88a06876b16341da453b8efe14ea37bc4130f99112e49f844a8c97260c561897e873b0b641ce4027927e009a1a4c64b069106d60da82c08de70d543b146ef83522a8a371c01b002e062a36fc021003a062a18bc4ad062d190e0188642829b053450246db8c3e13ba36cc48905dd1a1e3438a0a8d7f01dc07746bb847a14aa321c2ab0f41099613286428d73282410a89888d3f278c47743699c5e399c1b446918c2e1ec2345c7b50fe6200c143456789de07fc2b385da8d0f08ec177466d813a027c4a386170ebd17ee2ac85fa8cd71f745884081927e0202332c23f0469194e12e865e86930d24160417388162b2a0b1c16302e61fca18ac015001e0b3425283148c9b0f842d885ab0ac20d94177464b8fae188c1604643983a281c5028c090c461e22238c94108e10fe63b883f88c771f0c3e0831886c3282c1b08487048e0bda309c49f0b0105fe396817e8bef369422e42a18b420a822d9c0f1046d167e0b987f68b230604072817a8b0b2a1450644ed807e13b22bbc21b0945148e078864483a7384c7048e1b0f5238d40e9439d873a15da101c775040616a21a4c6a9140e307c61383488a2f31844858c7d14c1128e07886290385127e16786a9184e1f5c631846900ad00d6259803487ff31bc1ff444d889a389a0c7c8890ace21720c5cc31186625445028623140e063c0c5449d86aa253a245c5630bb50c6e18d888f0fe111de3e088890fe1106e20d8846888326f42b28738857b104c45e40ef941203bc15e43b58f02192a024c04907690dc61b8849f0c2510be1eb897e881f01cc17043f788be1c7a173c6cd0da207fa111c22305cd0f4e43f83ea879f1db41fb405580aa07f21e4c7bd01510dd63b689fe86bb049c201418b831607f21a9c45d0bfe368a16fcd270afa350426486fb1b22135c39282de85c71a641714349836a0bee1a787d685cf12741ba42e19412128c07781c2841b26842c041b58b9a1f5c42684c482ff361422786d508ba0d241a9417186ba389a0b3cc5918c2167a0b2cc8d05a9039e24588ea81831bb44de86fe804f039c173802705c203040b240e781820b9c21a8a091162026c6c289990dba399c6d78c990be231b46058253011e31646328c7b19221f845028837011617343eb8c61134a16044c7800b0dc60cc42208d331a7e1bec71d810d141a37fc17d83e3083a059c3c280930fd6157c20784331a521cfc39e87430afa34ec46280e709ae1e5c2fb822909aa296c38f8d9107920f4c1e781710e5205fc1068d6e804f030450482e7086a009c45882d302c9030601681b50b222824060855f01360d1c0ae87dd137a1b7440c8363020e1edc3f387e509de25142c7434792ee245a0dac2e70b22399c0168e3b10220d1c50489bd0dba28146368c0b04a6023c62c8c650be231ec648800b0dc632643f08331106e022c2e687d70abe041c63089a50b02263c156809b0e1a163c0da8c1f0c5229fc3c288910fde097a1a3cc99181631645028837011617343eb8c61134a16044088d850126326450485f118da302c129808f18b2319463d8c910fc2263c00586e3066234cc69f86fb1c7636bc04d87eb081e) (ReplayFast.packedGroup 6 0x2a3a051c0e5030205ea030c01b1419015e06387fa80a7156c030404f883e09fa01dcc590069006e04e801b0076166404f80930c2e0e1c4e589e3009e0b5c40f881d1022098c50585930a7e10f438987dd008e064420f83d7049e085c325894706aa091c0d181dd0d0e22a42b087690085013e4f189cb0e21006e372801a808f138c389401b83e2079400d86570cc228145038047083a1d92023c01b0cc2281c32b8a0503e20794023818500620542023c09f007602744e589e3070e006c32b8a050136024c5c282cf0d52023c0058b9911a204741a48c670dc21fac63185c50cc2281c41b8c0b183e11a402b82d5066219a43338e671c26185c71d8d85008e278c0514047808e0e8462c8dff1c4e36bc01a898f1a3e0b7a023ca0b048e167200dc09301362e6404f803b013a272c1c38e130c2e07c40f781eb0b3207946d780c100361fac0278b85059e1aa4047800b11a204741a48c670dc2318c2e289bd18de2ae416a8331135626d46058a051b5e278c7338e3b1b0a347c20e895300a628dc092814f056a2b4c06a89e30e261f740518047074903566b788ef0ed2259c2af8c1f055222042f081ad1bfe00142604053940a10744f18a0b0586091c1aa8419069a00941b3836d0b3a0e8c242815711de1a3a027c01b140a07940f581ef03e200ec049809d013e185c1c389cb01362e646d780c113c613dc37f8a0b0912091c20e8a230b39011e4158966803707940f581ef03e200ec049809d013e185c1c389cb01362e646d780c1170a0b3c354808f0016234408e834918ce1b844f18e130b3212341da8c6f12161e9455c82d50662011c00d804f051a36144d5801b003e0eb44f182dd0f061de43b68e671c7614fc20f892b124a1fa46ff8d1f096a19ec443824312a6010c06a870d06a2140c6998d3f1aaa135c38f8729079626544ef8da71b2213246b78d71044220ec4bf404f89ee1bfc5058489048a1672023c09b0126027c01d809d1396278c16e876d091a07940f581ef03e2185c1c38b991b5e03042cc81cd01e2011c4a38273009e014c0ea853f083e288c0128a0b06ca13dc29a876d13c61c4c29f84e31256249455584b50cfa0f820eaca0913c607f403881d509ee12c40e4804106310756505859d06fe29042588318839b24fc24689e305ba1de43b6842b083e24ac49281cd1446282c27b84b5089221fc31641cd839a28240fe807103b200f40e1807f125212c451a40c1970a0b3c354808f0016234408e834918ce1b844f18e671c2638ec6c28019003a0eb4179848d0eda0ed45048c6f1216281c3d28ac701ca2ae40e682d518b20754198867900fe1a244c78d1f01810bce1798591140d0bce50289e30eca107c1c287810b1a14ec50442dd8cae0dd2126c93511c108d6502841d046908de56385cb0c2908d650287650eba0dfc018815083c7276c50341b589060dea060cdff05bd026620588ba80df107c205891c807707bc0f8803b00de1f6c3ee83d70b22281c3b48a0b06aa091c4f181eb05860d3404c83d71416091c10b81f9036a28142468a0901d20b741cd830114460eac2cd4099928e1d7c18482fd06161d3c2cd82f313de12242b0870901821cdc0e4803d046901be37281ef03e200ec049806f0ed20934505824706aa278c4f7827f15a60a1c51185990b22281c16181e30076282c12389e303e207bc0f2865704c628143b280010b3a251c04c8a4083c71bb43b08a090ef20b744a3875f127e1f0c58a892113d216ac326819303c6201c11b42dd94160d5412380cf073623a42ce80d90ac22c2a127c4890906192a126c591140e07940f781f1007601bc50582c30dea0d5412389e313de0a1c511824d0dea282c12387690aa606d4502848d14121e4423783a9073509364a3875f0f8624fc4f48807101609344f189ef1416195c1ba89210f221de44958236849b1d94474859d08ae15842448769021d08de2248a40836b294c0ac80990b6501be01d806e82cf120c16381668343102c21d840282cf129423c40d5850e0d9406a40438552010a06ac28315a616842d5409982b21e3204ac2470b35024650582c3064901be50f8a0a80b3102c01684028077026404981f103de079401d809f00de01643b4855f0b2226643728a0702b2251c4ae85a30002164450382dd0dca157c3b48a3713c6258440c826314c61e0c3bc841d0a8608f4048824d157e2bfa030c5df10ca0f4202cc09912e2258c4b98093007628dc4f181ef09620dc4037809f03e216640f287690abe164450382dd02b22b3423c894700fe25742d1847f03420ecc1b2887f11020d34447841d0a8608f435d87c310020a1402c8aff1006018404a87830b7a286449b87f2812b1e640ab836d145901be50489bd141200ec0f881ef00de294c0788237012901be504877f0126026401d86d70ed2157c2f4806f128d02563b489e3093e205c1fd4091875e19fc486406f85a61b5c2af8769083a08f43298aff127e14f4237403b813a027c04880930abe00ec5038a0503e216640f7809900de107c3b686e51332278c318895d0f921e641cd867d128e14ac1f087ab079e08f42e085bd06ca0a1c49f846a812328142468a08807728142cc803a80df1644037400584b6316433c82cf036a059c344809100721854002818a80df024c502876d0b32157c04c81ef03e2281c32b81eb013e))))) (q (q (q (ReplayFast.packedGroup 6 0x51e0478c66827b023c005413184b619d2094c25b0cf1048e12d8c6282170b3c2e640fd859e1aa205dc0bb0b99021e058808680770c8401d405180a21992076c11901d900d6190803481ef111c11140eb858e06d2073c3910ec50316205846080b7042c02d408b9032079a040c097010102260568258810f21ac306869280f71b8403d407d8fc209aa03dc1f304d501563ee805480d702ec35440558a4a0a7a029ca0918da17c40a8402980721b8c3688236804f1cfc029401b8036009c10b8029128e27b450640298126157c1cd8029021a009c4b8897b158224fc03580a100f6157c4bd897100aa24fc083809b0052009c04b839b12ee206440b82d70c4e039c1b18a6515221e1c3bd807d035a1c54043407d89de1ab44d981ff0a3e176c0f882cd0fca0d9448f85ad032201f203dca09035a1dd404e809f0e0a283407e841d0eb601ea043c77500fd01f63b98a1880d70284049855f12f625c449f8107073600a40138217158201f402a893f0abe204404d8027042e025c4b8897b12ee206440b82d70c4e039c1b18a65036e1f0c0ff889d06de12ac4468887059a251c3f2807706ca247c18a83bf032201ac32a407d941206b44a387750e0a283407e823d083a01ee44882c880d71dcc3fc40558736009c10b802900aa04344a38413080600b411e8a0c80ab0e245064029804e25c416b8029042e251c12e865f141900a6503821708e21f0c506809d013e233c4a3402792e225ec02a8a09005201ec40c84e300aa28242f88c9902460e6c04582c11022205c40c8977004e00a4049809b0fd616d42c08c6d1816094c0478c6718f629843f0898f106e26b460f84cf1a5215f468f859502ea135400586e1066207ac26b8d851b221c9436a8daf13be0be44688b85173201ac62c86ea80d736bc4088d850daa277c6ff89951c26387c3998a0d102e14c471d88eb1032113c0bf845d1c4e38a40e988fd07e223ec11484ef0d361a546b7882b00d6099203dca07028e1e144a083cc80d702f40234029902e25dc1cd88eb004e20642718029140e04341048a0d13da09a44a3805b81d619ba013c05511d6048c1cd897112f62b0440c881705ae016c08d8a09004e0e4c08d8785140e104c44b40278e86026c29283930236282429888a7141a10342488403140e138c44d855f0c3a24fc01382310252223c166824b046612741b2806b03fd016e1cd805511d6048c4b8897b1582206440b82d700f60e6c02a88eb041225c44bd809d09c2104c02d407b882601ec1c48a0c80f7149408d8a09127e01ec54880930a62157c117809b09c6030c277807d059a0d941328aa50a1a0364098870680fb13bc29885da80f7046c49f85251412026c20184e310da009c06180930a62229c277836f03fe14342c583e1140e1dd4506834d029a08f43b3406b80f62ad202dca09055e281c49f81470f0a031202ac8eb02460e6c4b8897b10222b0440c881705ae01f408d86ef00aa2834206805a80ab01541c48a0c80ab14c41d0894d08260154049811b0352082410a856b0eea027403f84e10abe1c1408782af02790156292811b0dde06a425284790806138c1188129005a08cc0ee83a900d6157c083805503f61dd4102808702fa0db406182b10699021e5908495141901f60d488eb073625ec4bb8ac11032205c16b80930a6214942718029140e15ac3ba807f0abe1c1403e836b008e02f4101835f069901f649f8347017a080c1f0835f0f5a0b340b087f480f714242cf405b8352129415d83930236221423f84030862109459040558352129410d82190972078c0ca819d01e20154043808900fa016c1a684571035016e4f982f480ab2c8402d807b01ee071c02a43a989ea25543ba83a38abe25721d0c093023606a41048a07042a15ac3ba809d00fe13842af8705021e24fc1d18a070742225a1d1c413055e04f609e82db09c60aa406187ac827b1dd409e840309c6056c06184ef07ea29da1d0c13d0a9d048e5348819102e23ac104812287370e6c5348a048737206440b88eb0412048c502437589660dd21c2c62512ad0dee5068a0b048e0b2c276437587b20ffa1a4c9250c090c962b88e30822f045c28d412f824e04bc18fc1dd140d0c0628383650699015e02b87f085eb13a414042f3906e281a0bac1750f2d0aee1c9847884f31e5c15d8ae30d19053613c827b02990b7e5058811114901a601f806905dd079e37881e685bb271455642cd911e0d32164c7050e121eb40214273824e0682119c50d046503b641680ed03ed099645585ae84c7178c3b787a6803b007400b8a0b06aa23a212cc0b51201093e6cc88731b350106506841d1416091c2c283550de60b24276403d808200f417a42219416088401642458c521aba110c24b09bd07f65038c1d0c4607520f9c5170fc1028e503810d014504d609a81050c8907c62f288870bb503d60b580f510d5063e432818e8037006c50641ef84ca19e20f5c6fb0e1a2b8c69f41e583ee0b3412c41dd929a280a0ecc2cf0b7505860b087f083130624357417982f216020eacc270fad0736503877d07f906b60d4856a81ef0c7c18c81f3111e01d450440e381c603dc2214101820204d423941a3937620444c3415198f63242092c77d0f162862072cc3118661b0c3648a1881b7187c49c86bd0d5d035636880da818f11ac27740c19282) (q (ReplayFast.packedGroup 6 0x62c22e43f393160fca0eecc1d03ba281a0f7cb8503dd137660e8a07170a302c0ec826a88bb2e145cc845c89af2b4c4e94209970a0822259c09d013e13220cdca070a52252404589d7033612ca135c6b5117209aa0f7cb9911a207ba0b7c16f0a0d07765028c090c4607720bac1751af1127e6c28d330d36127c1a244d58aa224c2267ca070c3e2a0a264c9ed01d9129e5038a0909820e1650384a714110cee1c289bb020a0cec2c4835a894f0c7c253823084d72e1413542c99c660b2222ec8d10dd50896704845c840f281c4a48225040d131e68f86ea81bf037c503433b8a5225241c289bb0f8222241ad87f30676236c27744c58d361182260c7bd0967253415743b1926217dc41a86410d290da65038629129a14a43c283b083af03f40eb42c988ae0da2159c9990dba26f416442458776215433541878a0a1d1c4624009936e00220c2c2471419060e0a682b2830324fc29482310f0a0912044c1850302061c0c1808886a7005c1a944ad82622a7224fc835153507560ea810a893738ec35044979c6615ca239c77b0f0e28621aec8c50bb90d3e214835c83ab0d3c0ea40bb81760d3c08e4471829a0ba2237c73108ae11a61f18e12889f381c22744679a3e05fa230c69d1c610cf619e872e88bb0cf47104457932a1cba227c9951c4110d66c98da887cf364439143439b2236a209ec13d0dc1094e7338734844f399c353414d9cce1e3a005c539029a094c61381d9098a31842e287e1156e15fc6c88da713be265470f8c77153a349c69d87971af236346d1845d1c0e386c71a85730cb2002c37084d902fe117c38f87290e620f9c1a182271d210ae615c8a0483e720a40f94255931a0952043c0b5010d025604a8a0a87230e44505409987020262098c1230261039e08a80e68247042c091442f870210d4217444780ae030c0ff411d823a1f5a220c45f0e410b3e36682ce85eb0bd45064409983e0adc1db8c83190a008415f875111890b1e2b185ef058d058e3f9816308110bde2778042847f282c11f875f05fa0bda21ec4ef055110c613480ea885f102c1ae432d80161b8462c814c85f71f4c220400d873e0032144c0fd184e0bec2e4832d051110ae0318ad487eb1b3436883f4884b0984256432f89f6093c197437d98de34cc6c282c10d6a349c2978d3b036a364436a432f8b0e1b0218dc9b513561d2446187f284ab18ec18d41f386fa1fdc447883282eb34a469d81748113095419781f2804332140448c82803f008400f8aa0883302ac05688c487ff02cc05a88c4802f005c00c8aa087fb347c0db42fb85f6042a1faca4f03150f965058d7108ca2b221ecc6b511a217221ebc77515d10f46574852a879f10d41c983bc879b0cb463b43cb892e11e21dec11103f90ed63a6860d0e050e861c183a0876726ec3ef43ad878e08321d5c2791af10b0663782c0820b1f0449f88e1020a09d2196c123069e1b1a035cb990176234455d806b03ce0c8441b8a051812048c19643a9864217c40b243218d8e0c82144cc7706f5017e5068a0b09061074123835505e60e44024835100be00c414443a18596120c437439b8f2e06d2190cc6f18ee0c840b04391848e120c01f437b953a00a4106431598de0c5450441b79a4e06da111c93f04450b0636382c085b71b1c1e34033940a0b6c01982a886c712242ce434790fe28a20dbc191036d0c5662c87cf06290cce1618578865b31bc63b8a0902ca0584014832198b21ad2177c56105dd0c56106802915390ae620e85d104fe08f40fb80d105710bd61c8858485e7282c123848305ed0bbe505824709060bba16aca0d13960ef2167c12915aa347c15f871d0dd503760b580dd03fd0b2627b801b130d00e615f8ac700722a82163c5ed08c617d422642c198ee083215dc7bd00ad05f6693817c854f0e240d041c994120d440e482a6835f01fc505412f8f7a04bc50683890816032c00d80a90712049c02c40cb941a282c241835506f5003600681af01950ac656a8029076d0a961b2835509bd0a7e694859483b7076c2fd415d86fe22ba097ca070f7a04bc00d815d05ae282c15d88e4825f281c4a68529053e0e4c3de82a5141218a43c2812f07620ac41698a0508260b34054840306aa00b450542bb86aa0b32152ca07053e0a943ed88b4854b0e4c1528a0c85631f6c45a42af937a0f9214fc29f140e25343de84c7141a0a9450387db11690a96169888f000208cc505801b069a251c1b2812b114a016214fc38914190a5e241879c84d72344094425d929a28ea0fec4130805075e08581fd181506de2bf81b715c634ea0e4c0710936075c0e4425b854a090c14142598a260eba11bc43b06b908ce0d484dc845f0e24201411f81b22834241811e8447138c513421984860a12085c10b0fae131451f81d8841b316454e81510be231bc35a4209973223442e442038d6a0d3c09441f38eb20cb41998a2c83d7184443541e7828e242a0eec1d90d69017e567804900bd074e68f857f036e239c69d86df158e349c363820c817702ec3eb84c5147e160a0e3c1230d8e302c31182f3181101ee365807a80fb04f40a386e1121601f208ec06b023906de6ab84c8836b355c26a419d9aae135a0cac98f03d506464c78d4082ff254c0f5417d92a635020b0cc8f05a905466478580829b0a5c632400b852e002a047c08f18c9) (ReplayFast.packedGroup 6 0x270c0b5868509de1e24339861f13ba25b429288de8107163c50589990036281401b81a91282157c1698a0d083a020c2b5845b0eea251c04e809f047a003c29580430f8617842ef8af10a5207fc150816b04c211aa041ca0d094a00dc4a080fb0106282c2af85e103d1020e1b58a05083a0b4c50589990036157c1a6809d013e0d9450a852b139622940b5801501ce034408a80f10c02073427788fd11ba237c3018973010503ee60e8a0d1932302c5c280fd0216051c4688a0501362e6409187e11576282c09e8d85006e384c6b78d3308ce066c6d78c6f02f20ff42e1845f1bfe1ca462c84dd083618cc0a080ab01f5050613f80b101e61fb44ef82490e62347c0a0427f9b5e35bc231872d1a3e0e8a130c35f059907a61b582d3140a0d3404e809f06ca139c29583bf15a604541eb408386d6281420e82d314160d340e6894706ca285458480d101061f620e6c36b083a0b4c1a6894706ca0344552414187560b846c6869512621a6c417846109360bea07dcd851ade2e1407e810b028e04f446881230fc2119c22f8daf0e5231bc699841901f6177468f8d8d05c20df434a89df0bee0924417873109360e8c17d8a550c32118201bc037039a0504004ca0b074e164c4cc801b00121dc4327855f05a60dac1a68365142a09fc131885f10c61fa20e6ca05028312cc5064037806e163a075c5d103f100de505855f003607344bc809b05a6123c3b88581006e09841b581e9069a027c1b28399138628340a0886e806f282c2c0877105a6266400d81a91282157c2948a0d01d600dc3e4835f059a038a247ca05141a12ca071c0e303fe12a424743498006062c24f42e19a662e1401c8599057d07362fa87891256250432783490ee20e9c50582b31332006c2af82230dd21f2c12c898700ee21fc469844905c207322faca05141a12ca2e8c4e31169169e2ac80e30e0510562d181f886a72b5462c812885db0bb405d82c119320182190c353105d096612c8036853b29244bc87db122d099e133829c85c328240d4821505c1013e4a487dd0a4e013c48d416581fa02ec0a3890b18de0bb42568321082a05922c0c7710a01151668f81b487cf347c2e543cd81760f321d1c3ab1b1a0d0c4ef82490bda0f9c17485d11c5e0ec441743479292157c36e808b0ee2193c5128a6907460f7c39d874109c627744ec8545123622a41a385a6884b1dc42dd842485f70f9c2e882e884db16044174035806a0dd4694826c802702ac17d400f801e004c46741d581fa07540eb42279c6a089a24dce35093515ce71a85728bdf38cc11345ed9c66126a2f4ce091c35176e70386aa832334a40c845d19c7619da129ce3b04a50f9e71d86a2833b06741f3445f88be0f9a14dc29b0e3d17360ce871e8b8b067439041238246171213cc6c70b8906d613c81b48b9709e46bd45c98f2e35ea1d6c9990db1071e0e383ac8b7b06943d9400991160022006c0150019071e05d81c688cf0cc423345498fc201ec23343938a9220243fc42eb85d600b215ec39305790d1e2af8881068d158e62c8b851816042c630856314090a764f9829c83fb046c0fe45a78cfa169a167cd33059d0f4e27189fa81eb282c1e980f48b771b7439e883e8b6b252429488890d1500e669983b70072131a2c9c21109c616d21e0c56f14161dc444489290b36158419585eb07821ffc2c981fe86f327b44a342cf859e131a13fca0b0abe09bc1ed8378829705240a5827e8b6b2bd43dd847c8b671be431c43d998de282407083d915a911f6108847c80e727b4504821500e513361f5887f099916ae02a8a6911d5168e28787aa83d71acc35b81ea8b4320643ca407380e6132205dc0bb03ad167e43b818b0819167608c809c8b331b7c466436f89ea02841b74073905a01ca2caca07183e04722c9c58f0919161643c84728b07181c1dd4581906a24c22beca05140e20dc60f88d11732302c64c8b8518b20dd22b2c565078115e60d281b903761cac4a3440d800611721c0c40d070222f22b8cd8508ca1fb21f2c6990a8104a65c28b9911a204a2101cc1f140e2344101403b9b0a0f92002c00501f600ea2b1cb850ac5007e2bf81b7003e0ffc2df82c08ac723441d6417998de2e140858b991576048c0bc44ad824631da162c7b3058a251a1e3c5690955047608e86c7193208343098c09106e0f1a17dc0b305f50576161815c85f71b7417d448188ba2b221e0c5590bbe1f420d7ca0b064e0f0209ac61f026a20c2075c0eb035d076e50486510436076a09aca87026a237a20dcad5082a0eda1abc357040a106a1d6c3ad0c46105460584ac88fb266c0fc410394121b744de810310e90f1e62c83c685e3361423282f0845f046c206802d045d0f061e0863485f718a43c282fa82f331dc0bc4411942e10441ab820509010f2e23e83ca8ab7116c4a345518d2e1c022a7c4650a2914fe0fc84e309a5149627788f70a49080e5c28b990412080a29dc23d0716016229cc1050266138c223452f879207e2122c93f11121f04099824505b9149642c84ee8a3708fc4a345079416025418184f489ef147c3fe448d8bc2219a147cc09170a23440988a05153a0a3c64c8129091a31ba27ac3550c11109628081fe84e70e241394011884a0044264442586d627b421244ed95a61e82274c08f027902661c080990256191c250894689bf))) (q (q (ReplayFast.packedGroup 6 0xa7c1d581b7033a36341a189df05f212cc709872d04a60ba40a685ed049237fa0abcc99170a302c08580fd03ce1f844688a051416157c4cc8a09012e026c0bc8021015e064403e81950c3e28346d789411ade18d40ab82ad0afe05c44dd884f11ae12ca0b8cd6f1b0a117c01b8d85114a02b4502841d141635bc68f8555053e0eac3528d8d0a2a24c42f982f9029237fa0abc0371416058c04d8c0b193200dc04b8a0d1b5e281446881791a3e055a0b1c21107661b9c1ad41579b0a35bc5c280fd1816042c0a3813d03ce32643f0846707fa117c69985c31082302c5c28abb1b0a0f7401080b118de042c6b78c9918b204a41be8ad513be0eac17c8d8d015605246ff40af98de302c64c8352815734cc1d84097812e27744da865a812f163c6ff8a0d1b5e32645c28c0b021603f40f387e100fa2824502803711a235bc50580ab10220b5c6c2809b02f2065404b835f1042347c3178d9b036e34cc1fb88410e5202e42598e12812f32645c28c0b021603f403e81e70fc223445028037141602ac04d8179032a37fc5068daf1412157c25980971c26282c4088d851ade02bc05980f308c60fdc394872d04a60ba40a685ed0492277c3f68d1f036d025e2778883140a282c05588111412283404b84b31c26098c156809b1b0a37fc20e84ef04ca2b4c68f825b0006077a05cc7ed13be35bc5058017049217742378d8d04a624c4174882f0936053204bcc99170a302c08580fd00fa079c3f088d1140a282c0558811013605e40ca8819102e08c46c28dff141a36bc50489991282157c6b78d3307fa14a422f87291a3e210405c81f503da27643b982a309f2011c3cd83bf0b5a025c31281ff0526055c28c85c106ee1abc0c486d2817336bc01b8d851ade282c25982631c2602e40b841578f6e058a05cc5ff002f005c20c8260815702e45068a09140a282c01b8999039a0d7c04d80ab1b0a26ec1d981ab0dce0d6c3178307060a12cc0af8198815735bc50581cd1a3e32645c28c0b021603f40f387e111a22814504809b02f206dc03e817f06be37fc5068daf006e074c22f86430e5212cc7098261015602bc27780b9141607341af8a051412026c0e9862f05a2251c10b84e3141a03442598e130b3a0ab46ff841d0abe07fc13885291416026c68f88810eea1dbc2d2815703be06f4031854084e30f84021850d049606fc0fc426d9b1a099e4988149889e11bc12982e9029205320ccc52912ae15dc0cc426181e600bc3f6872d13be094c124819a83a732645c28c0b021603f40f387e11a3e34cc55b807d02fe37fc5068daf18de2824502803711a235bc55d817903a621040f4cd6f08be1ca450584b31c2607a405580f30fda277c124846f04a60ba40a685ed09360c8401741cd941626642af816b0c6a13bc0e68d851096214c04d8442839b282c2af899902d613bc1328d1f15a605543b787731bfe2814506841d1412073415684b304b6384c001809b03bd073664c8b851816042c07e81e70fc200dc505855f1332347c6998ab700fa05fc0aa876f0ee618d46ff8a0d1b5e31bc5048a0511a235bc04d8abb02f2074c42081e908be21e439485050bfe07320efcc99170a302c08580fd00fa079c3f0817f141a36bc6378a05006e23446b78a0b02f206dc22f872902e236342ee8353053d02e66ff8a05141a10746d78c99170a302c08580fd03ce1f8403e8c6f1412282c01b899911a225042af8d6f014a029c3ca82110dd227646c285371302095c03b84b11356347c0bf809b173205e40f481b71a66117c294872b0e52167405c887f09660394709809f128e20b435c8c1d076e0a7c1d58d8d039a05c42f1877d055200cc57486c303be14cc2fe40b982d60554128877515a602e20f4cd1f118a35bc55b857f08be1ca442085dd1b1a0d0c4ef84b31c260924237825305d205342f6849b04da227a0aac16b02a907363b784b31c2605c61a189df049211bc12982e9029a17b424d817109aa20ba0c4c18909a1066e2f6847081bb27744da8984806f00dc06e8a0b00360984504858f020611441ca8a0b0b0207fc22a853e81bb282c00d80370206163c01b82d301ba0d7c317852905a6026c50487851282282c4cc8143059a13c206eca0b006e2824506809b0f0a14a40cd84510c52157c06e89410abe178445680cd03d208c448781cc81bb266406e4261941226f432441cd8f7a14820cdc03714120fec50541498bda126c1f18e13105d03362f0851d04ca033435741378aea2a1c13840378b1e00da041c41d1c4e38a41f4849307da099a01bc083013600dc07dca0b05a625042af801b133226ec19d836b069a0d9450a816b1096214c42784430db6235a041c08301f600dc2c782d31416006c0a0835f0c5e282c00d814111020d7c43f83a713321dc432789410abe14a402a829d02860524306861f04de1c3c49281370e8a112446f41498b021dc4327855f09de07fc1f082570ed619f4382414389521edc16687f28283282c4cc87710c9e25042af89c30b4629f40b585e50bc613bc306861f04de24ac49284b5085a237c0a1813714920a4207dc2d30b1e020c01b8a0d01f60d7c08a862f1416250404182d3006e163c07d835f0c9e015414e85291332006c04d85810abe15d42b682cd01c5045620e81a90ad6116c0a48a2f128d03ee505899900361dc44a0855f0f56) (ReplayFast.packedGroup 6 0x282c04d85ab141600dc0258771002a26642af83af0166302464c8daf17321dc4505855f075e144c4cc816b0c2a18d454080dd00aa234449f8c6f183e281c6b78b8518b229a412c820314921ba456a81450f7a088c07c89e913b230cc36782e7033e1842059c6710d0a19fc53485570ed500560258771141200dc5038a0b0abe0b4c5068999003602cc317858f06ca027404f858102aa05ac295860d002a05c2059c09b006e31bc5038a09141a31641018a0b009636146b78c99170a307c0ea80fd00fa079c3f08b9911a20a240ca8d1f036e117c6d78dff0e5234cc420812506be045460482b100e236341a189df0172384c1248731016616042c740b38686277c1248d331a3e35bc5058b85017e02c405980af01e6185441782cf09361a5426282fa824b282c00d89990ee2157c12c8a6912f21ba411140bf88c60e8a05cc055141206a4534801b13321dc410a855f070627b42078121128e163c496858101b205c42ab853e809732645c28037183e075407e81e70fc2281c5028837181607641608a09013615f40c888d11732282c025807d032a316410a8c6f1b0a36bc6b78a0d1bfe03e415680a3013e00442bf8e1308be347c3948d851ade282c14f80bf1c4e38a447e8229017103e66ff8a0d03aa03f403e81e70fc20764160819518de36141fe807108be36343948343017a03864ef8148817f361414f83ab1b1a0d0c4ef82f90e5a094c174814d0bda108449885f71b32366c146869510ee103205ecd85126217dc6cc8d9b051a1a5443b8003098d012e50580bd06be006c6c28d6f19322e1401b8c1f03aa03f403e81e70fc2281c50288371816076416081951a3e06dc22f809b0afa06445048c5905a618bc1be8daf13be0be44688b9918de00e434a80711b1a17dc699810d042a027c04e81ad040a1bbc25281a9141628346ff8073083a116c4e5875b089e384c02581f7159a0094398882f045a163411c80e1093626e415a80f8817b282c00d8037140e281450481ad0eea282c2af858f077e250c1d7809f013a283422d899903ee2c24000893f149225e405e80bf122d03e619282fa81830d942d140b5836206cc29540ab815e02c405540ad80e213fa04bc0e510f21442038cd3302e900de5058097074e030401b881705ae23ac298836b0dfa168a01bc941012e193c07c81371416040c30680b5015a03043b889990abe00dc1af8176806f282c01b80970ee203e430681031282193c092899901ba283410f80ad01820e9c2af83af15022294569850f03f205142a384cb12360314342828305560d44505855f133218d41b587d900e2163c3b88a0b0abe16b40a085e50bc606bc18b41778c5e0b440b8c215013e251c41680e914ee1c0a092c9990aad03e60608097006e03e41af812505ae0dac1a641259416025c1d387710c9e157c09280550ed607e429f841f0f7a13bc05480430b1d049601b8a0b13320cdc50480dd0182025c07c888106be21fc32789410b121ba429b89810c5e01dc25889ab05a2027c4a383eb105a1ae429484b90946191207cc3a70ee2193c50589990abe0ebc289850f11d603740b58a810c6a05540ff853110e221e40a28547099607ac50c812501f1030604b80550a520e9c3b8864f141603040bb80b1016a1ac4306861f04de27e4495892502de21fc0b8812482ef00dc5058999012e0e9c02a88eb01ba1dc4327855f02ee03343b581f90a7e1ef427780a90b1e107c50587710abe010a0bbca0b00aa23ac327816b0c6a0ebc0aa84ef0a2616240ff82230ed603ac438887913b213342e380f90fd105c63a588f70c1505be2af816f01d6171c2e085ac82df16243748534819b282c440835f10fe26641d3805511d60cdc50480dd0a52193c4a085890dd2160429b898104ae01dc25889ab03fe0fac25481430f6e12e43f982d10b9e1abc4f084a28183282c01b8097141a26641d3805511d60cdc50487711282157c060860d0f921c0c52484b30f7a209a060ca0b012e0e9c02a88eb0ee2193c0608a0b13320e9c02a88eb0a521dc44a085890dd2160429b825703fe12a43db87f30b720f8433f855681831dac29f868509de0f842c74097941600dc4cc89410abe281404b8629066e1e1404589bd0dba004c40b82d7046205bc317858f06ca033450680c1142207fc259810682df32646058b8501fa042c0a388d1141600dc4cc809711620acc19b809b1732048c3f08abb0116205c11889d913ba36bc6c286dd0f0a18a409e8a051282157c6b78d3308ce14a418f81810312043419783f7141a37fc20e87290866158c39e8741030e0ff43f689df029224c46c685dd1a3e2102060c9bd0a1203040bb816e81af1a9415a85e101ae2a920b1c2530bda060a0abc64308da086407040af9ade282c49884450155025e5068097015a02c423180211b5e32645c28c0b021603f40f387e100fa2824502803711a235bc04d8179015e06540c881571a3e0a7c1d581b702c6282c1af80ad0162118c6b786430d4a12cc22085151c26277c17c872d04a60ba40a685ed049237fa0b1ca0b02e2058c6c241719ade347c1d58a09033a36341a180ab13be0be419e825305d205342f684210966384a0abcc99170a302c08580fd03ce1f844688a05141600dc5048097013605e401080af032201f40ca8a0d015a02c42318daf1ade055c4088d851a3e)) (q (ReplayFast.packedGroup 6 0x6dc220872907661b9c19f80dd141a015c6048211055a24fc4448055031e14fc27182e7076e0a7c2ee851513be0524498869700c6316422e40638c2a018c27b405b806e008c0158a0700b62832051c22508de02ba02dca090352085450589990ee2157c01a84a5076a027404f81cb01d214aa02bc211140e08544dd810d14d2015c1d984b7027e163c0bd80e9128e000411e83350182052a02bc45b022a251c1b2858f00021052015c0231416004401b8a07005601161d986e70dd2138c0d588b1102226644dd87c1127e1dc42af80811112063c29f805703fe04145048215076a2b9a015c9bb10221f0449f8211010222240c78a0d008a0e542dd89cd09c614fc015404590221f044dd818f1112084449f8a690172138c082844680570aec0ff40239416004401b8a07140a01144588023013e0ecc08684b7141206ac2c78a0d013a085403987751376282c4088999140a281c2af810505160554078835f02f618bc09d830500560ae2022ca0b002200dc5038a050046028c02289dd13b2282c40889991376027c2af82d30c5e02741b28a1504c6213c193893500b62832051c011006e281c5028023021a282410a81ad0dde028c2c782050eea28240d482151416157c16980f70c5e07241b282df01ae0a8202dc52b016a016c3a980e681af10745064023802228140118a0b008a276440889c50f8224fc44480270ade0b7442f88630136283406b88890a3e22543f9880908e5035e4028103087e12ca05ec1ad0b1e1dd42468a12804700dc5038a050022005650487c1127e282c4cc8811137600541d986e70dd2138c04e809f08ee27a4040818f0a3e12a419a81ff000228340768104802b282410a8a0d08b6251c50481a905a61294259828b001e03c418981c280230054008802301670e543b88a0b0abe26642dd8035066e205c16b88eb0a620304317403594160b4c00d862f0b1e0d940aa4023802a00441ca8a0b1332008c00a8a0b056627644ee8011127e0e5400d845100aa138c4e6853f0f7a00644f44023866e015447540198dba16ec4cc87710abe17ec51283931425004600a85f11b0a36bc5c280fd006e307c0ea8147140e282c2af8d6f193228146058837021a076413c87e1002231b42bd8a9d0046266419b82d701362e642be88d10206064405982ad0c5e15fc2c78365141a00643f6803513be177427f8daf140e281441b8b85183e075407e81471816076413c813d19321f84198857b153a06542be8191055a15fc22f834b029237fa059c02300220054505809b11a200dc2be8b99140e281441b8b85183e075407e81471816076413c813d19321f8419885f118da15ec54e81951b0a36bc6b783fd00e2117c6c6834313be0be40588a0d029237fa01acc99170a307c5038a05106e302c62c80348033107406b8019045102c65028837181632645c28c590179008e011809d006e281c502801105a618bc1b2858f013e0434505855f1332006c081815502d613bc3ba84e715a60f445064023802a282c1598d851ade00dc5038a05106e2e1460f81d501fa051c60581d904f204f464c87e1066200542f8801118da15ec54e819507fa117c6d7809b0afa01c46c6834313be0be469988d11732282c4de86dd020627640448a0d1bfe316405e844f08de02bc68f8022815f176c24d82fb1c5e11a423040899a8e352420c83ff0cf6231440581130b0a1592011ca05106e302c64c8b8518b20902008c037140e281408680151416157c10a8023013e15e40fd8775040a02244cc82b3137a1b7419b89dd13b21c2416b873b0e8218bc2c78365077e16b45098a0d0bca29b428484bb00220932011c037140e281441b8b85183e075407e81471816076413c813d19321f8419880150be2316416d8a9d032a36146d78d6f07fa117c0118037140e281400a893f1416157c04d81ad0eea163c4cc801b056626f436e89dd13b21c24087873b0e361c5438c8155095621fc25d862a804726f436e809b0afa01c46c6834313be0be4506893f1b0a36bc505855f0966041c011804a81130dac5038215021a0b4c25280f7013a02240bd81c101d20792025c1491bfd008e68f80ae8043092422b8162802b282c0258021002a0b5c317858f06ca168c53488ea802b282c01b8a07141208540258015141a36146b78c99170a307c0ea80fd00fa079c3f08d1f02fe2344637802101362e6414481b708be36bc6ff872901660d7c317858f013a027c1688581024207dc41681fb01d205ec09f8c0918b202c423684af00461e82059ca0b0abe00544cc816b009600dc5038a090ee20ebc28986151b0a35bc64c8b85183e075407e807d03ce1f8468f817f11a231bc04d8b99051206dc22f8daf1bfe1ca450680b318123164058cd85183e080c56a829f075636341a189df029224c42fb8835051a137c34a40219416012c04d85ab0096326401b8a0711a22e146378a09183e2e6414480151b5e316410180e11812282c01b804b002a37fc6d78d851ade2e1407e8c1f03aa051c09e81e719321f8423383fd08be1ca468f8d331082266406e8125110221fc50687711412157c25980b30b1e384c3e281e9089a02c4010872d15aa0e8a070cdff1b0a35bc5c280fd03aa051c09e81e70fc2119c1fe845f0e52282c68f88d1141a31bc50482b100e203e46c686cd068602bc07041258096) (ReplayFast.packedGroup 6 0x1f8455b832d08ce36bc2328d8518de2814605857d106e0bb414f81b518b217342b8840913be0be41f38d8d1262283402540478022282404f809d014a2832012c011004a06141d38a1f127e0b0c1aa8a0d008e03140318011127e00940238a2713ba2834062864f1236132c2c78685143e01540c283a705860d5427a82cd050e205445a80eb100e29242a986830f8a142a031c0550ee2193c49f82cd0142275414380eb07f202142a982f6808f347c03180251bfe28340088a1f1a6632645c280fd06aa026c5cc803711a202ec0f387e1156e051c09e8467074e0b0c04e8529013e06143b8864f0c4636bc2328d850fb6138c1668531008e27744ec88ff010e30241ed8abb05da21042e6872900de282410a89ed06f20e1c090882d09ca24b403a80d905c501be709806f058e122c231406f8e5a094c174814d0bda09244ef8c5906f9011e0088a1f074e138c2a987db0a6201545248a0d0a5206143b8864f127e0b0c1aa8789008e01bc51185a10166029a043c7db0a6214a43b8864f127e10744ea8087014d02ce341821f06c501f615f85c8804b004450f8d331a3e32645c280fd1816042c0f387e1156e11946c28147006e281462c8549106e0d5404d8abb058221042e68daf06fa277c1a585290b1e0b0c04f8063059a28346ff824700e610743ab82851c26009456982490e62094c174814d0bda00bc2f08905101a0f92031c0111412027c04e80a5141900de01b8a07074e00440318a1f0b25018e64c8b8501fa075c0f387e11a3e281c01b8623183a018c60481d9058205f403e817f002211946c28c6f141236bc50f8d331082173404d809f1732153446882b1036a15c44ef834b141a02740528dff029224c46c685cb18b20b82052c1a91396059a023c011143e0d543b8864f1282245c48e8a0d09ea136c3ed841f048e223c5698287074e011c1fc85310aa614a4052406380c6004401b8771140e193c4a08a1f06aa0b0c04d858f026e14a44348a0d048e10741d389dd014e132c48d8941143e1a0416183550ee213d41668285102a021424c880703fe142c2d340a789c60b341428553014b11ac17b4063806e281c3278941026e018a03bc4bf140d018e0088a0d048e1dc43278941143e0d54161891d074e011c2948685059a0a142c48553018e16c201bc58f006e00445028a0d143e016e50387c1083a091c1aa89410c1e02042da85291112084402b87db0de61fcc10b828509861884406856680af08441ad4037983a0cb45c280fd03ae079c64c87e10022287c23384651b0a00dc6b883f71b5e302c5028a071412026c468817907fa15c44ef82f9141a013c02b80711b1a24c4025405791a22e646058a05183a281c6378b8508363164094404f858606a425283710eaa0e3c4a340378abe00445028a0900ae018c02d882b102e25a45068011140e0d541238231009e281c1aa8a1f058600dc4a084c306aa12cc06184d70ead016e031805700b627644ee8c99170a03f40eb81e70fc2004450f8d33140e281404d8c0b11a205e42e18c1d065a119c50484651b0a283403b887f1072347c42085cd014a06fc5048a0519322e1407e81d703ce1f840088a1f1a66281c1aa809b181623440bc85c300ae016c0318a0d13ba276403b8d1f1082091c4cc8daf0462029c503801108ca361460e832d170a03f40eb81e719321f8423385cd1a3e21fc4688b9918de28244d580e51bfe0edc39485450ae2277c0a489311b1a172c62c82e0814f26040278a48814b10744ec89dd1332004450385291b0a36bc4a087dd0fb6138c4878a2309860e5c524862509661df44c086451bfe384c4d584490d8a1ca41308505073501de0088a1f140e0d54161855f128200dc03b841d0002134c04e84b3128e04640688aa509de149430f845280ef00445038355143e0b0c2af809b006e10741238999128208c448d80a7140e14a42af80a5140e14a429380770326065c1dc825c814b07e43128645032e01dc25a80a4814f26040278a48814b2b4c2d74037848e14a44a087dd0fb60b343ab8285098600da03bc5290abe12c44d584b50b5a1dbc13b81f1110e01dc4d782550e920b9413e406380ae016c4cc801106aa0b0c50f8a070a52157c5028941014a029c3748819130219742a584b100ee2834123806310fe02cc12a81f30652256c14240b3848e26ac4ec89dd0a52250447f82cd0eae0a14569846b0f8a1d2450c80b311820c6a059c63d0b0e02be36281fe80c710741238077096214a44a08063048e27642948941121e0b343ab828515a611ac2d78251096a16dc06d406384aa07cc19588ad109205a40ff84230f3d016e00882c3013e28240d484a5013a26fc506405780220d54161809f143e281c294855f140a250402b80110586027c50481a9094a02744df8a0c80af168402b882b102e08c44d686f707be1f7404e82cd042e130c0fb8a0d04761d5c01b828680af16844cc8011143e281c294855f140a25041f983a501ba283449184e307be10744d686630002134c3de863f116a17e441c888704ee05bc2d485ad128e2b4c27780d1099e054a01bcad308d6274a015c29f0755008e1c782d9094100460158023016600443e08037140e00445058811133226ec011805b005637fc6d785d51ade32645c28c1f03aa03f403e81e70fc2347c0bf8c6f11a2282404d8b990512)))) (q (q (ReplayFast.packedGroup 6 0x14c0088a1f19321f8423384651b0a0094007839500aa00640288d7107ee347c6368daf1bfe1ca40128055141a0e540288d71170a2e6446880bb1a6600442328d850be2326462c87cf153a21040db80490ae2080c4ef8ad5015a052200ccd1f0022287c6998c99170a03f45cc88d10176051c00b80530fc22adc2328d85027a119c01285f1001e0da4636809f141a00840258c1f04120f3454e88410b9a384c02a8395127e36bc62c820315aa06d42b889df05f237fc12487310052006c159808b0a7e27744ec89cd09c60064105402980220b0c1aa809f0042384c50f8d331b0a36bc0128d7105e60e44195856514aa0e8a00bcd1f0022287c6998c99170a03f45cc88d10176051c0148c0902461f8455b813d08ce37fc012800f002e283436e81850ee211946c283551b5e17c462c828f108217343948049183e011c69980fd0176051c09187e1156e11946c2813d08ce21042e68729058612244cc8091007e35c40c581b706ea15c403889df04d9011e023860d0e7a1c2a023c0250dba1dc400884651b0a0cdc2fd85ab118a35c42bf804680a326644758336809726f449f85290c521e14009859713f1012600884651b0a009429486290f0a004c1a389f91ae20ffc0db80478bba15c46c682f104cd00a66ff801105860d54012800f143e005c50686dd030a0da43b88d1f170a03f45cc88d10176051c69984651b0a36bc64c883718b2145c2a487e1156e00a404f89bd127e14a43148785002602744fc84c90b2d00a660f8209023a21042e68729006e384c014860d0e7a17ac023870a8053004450f8d3310822adc0c28d851b5e009402484891332166c6b8832b036e00a2024c0250dba1dc400883370bf616ac462806a808f15841d640298aca0d7401440378b7a27b44a3401780220b0c0d484a5013e28344df809c801f347c00b80370022347c00b8a0d140a1bcc0108483083a091c50f8d3319322e1407e8b9911a202ec0a38c0b02461f8455b84651b0a04f423380250be231b42568a9d1082173449f82c306aa36bc36e89bd094e20dc0868dff05ea1ca402389bd13ee1f0c0078946808f15f462c8047036611d413482d50eee0124000853d01960b3451187c302ba266404583c311ad011e0088c99004a17c44688b85173231b42568a9d108203f405d814702461f8455b81b50ae2277c60f89bd0dba040c2328d85056e0f9c6c68931014600ec1a2899903b6231201bca0d0022287c6998c99170a03f45cc88d10176051c60581230fc22adc2328d85027a119c01285f118da12b454e88410b9a2aec5028daf006e15f40da857113be0be46ff8149126236342e58c59056d00de012810318da2e64699801108ca36142f88c99002623141cd857113be0be46ff8149126236342e482bf15aa3164135402193da10c200bc011004a281468f8a0d0de600dc20e8a1f1a6632645c280fd1732234405d81471816048c3f08ab7027a119c49f82c308ca36141aa8daf0be2011c0868c5902622a7442085cd1bfe1ca400b81a7037206ec41681e109920b345118765046a384c2c7848d005e0c6431d872d00a20abc21f821d0afa06d405f82611ae1005e6d78011143e34cc64c8b8501fa2e6446880bb028e302c09187e1156e11946c2813d08ce00942f88a0518b204c454e88410b9a1ca450689bd0dba24fc162856b1c261dd42c7802113ba276400b8e13004a26f436e893f002214a43148785002629fc2cb88df0a4a175c2ec87e30e36352403f806a802f15f40da857113be012c4988d8d07560f9c6b882bf0abe041c00b4021804a26f436e8011048e0b0c1aa8daf056629046b8803f0b3606dc19585710aca277c52a802080d70e6c6b885dd0051011e4de893f140e0c7c29486290b1e1e1433185fd013a1324260859702020f1c1cb4037813a0292014c54f1b1a277c0a4824912621cc441a825314aa066a012c011143e00441618047006e00a45068025008a0044040805c80af0e9c02b405d86aa0d343b889bb14120854283831106060c3c24488a100ba06ac4c085830e09017607789cf038500a65068047002236bc68f8a050de6026c6ff8d3319322e14605810b18de00dc5028c590f9e04a40a8884100d62adc0128889010223445cc80fd028e079c2a488370f8224fc4dd801108ca01cc19d8105005215f420481b50b8a153c39489df009615446b88811066a063c3ed8446808f004404f8a09004a00dc10a8a0d074226ec13a80f1141206a41ac80a4805334cc5c28c1f03aa326460581d9058221046378a09173215f446880390b9500966ff8c590022287c6998c99170a03f40128c1f03aa079c3f08d1f156e11946c2832d08ce00dc504809b173231bc468804700de0a2442085cd1b5e1ca402e8c09141a080c15881b50ae2277c0a489311b1a172c01c8029059d01765068011143e34cc64c8b8501fa009460f81d503ce1f8468f8ab708ca36141968467006e282404d8b9918de2344023806f051221042e682091b5e20dc62c837d13be0be402589311b1a00dc0088355013e01cc7098a0918b2107441b8d1f143e34cc64c809b17322e1463788d1051221040c28285144637fc124873104a60ba40a6805d0bd901d62ee80711a920ffc215405d9c4e00bc02e841907b201f2037c03711a2004404d8b99143e34cc64c8b8501fa009460f81d503ce) (q (ReplayFast.packedGroup 6 0x824503800513c632640e380bb18de1f3c07e808f0a2e07bc0b08d330b86106c31984e906620654008819d141a36bc0078529129a046c68f82e107ce363421a89df05f2013c04e86f30045013e60e8a0918de2e6462c88d103de2e144f18c99140e106c1708209038e27744ec800f122636bc6c28d6f008e1a546ff844f08de00b2026c0550ee2003c4cc855f0b1e027c04e81550c2e033429780588097027404f8022805b003c503811b0016027c04e84b314de384c0168421006208f434d8025065e148a002c09b000a0acc5048a0d006b003c088809f013a29bc30b802d047a20b40ac81f68047008c0074025813e02744168116800b002c0028a070b420e9c3b88529129a26642af864f0b560f4c43480dd07e61a143f4887f075d00161598a071412001401a800f013e027430b8a0c800b281c2c88b851732234460e8c0b18de326462c84dd0836009400240479ade01c46c68046809331646c289310bee36646cd8835051a167c34a40358016164450f800f023626642af84130806109c21b802d05320a54125803505ae00cc04f8aa3105a12845064035849616844cc855f12fe0e9415284e305022b4c2c583c9149100ce1b5862f063a0ce41804025801e046c04e809f141a008e123861700b10016506800f124e36bc5c28a0714122e6460e88d118de00146b7807102ca06440088d851b1a10d44ef8d330c6603f462c808f0176145c2748331032a067417c800b0b22326468f804705c21a540118daf170a281c5cc8c1d11a231bc0028d6f00e205940c880111b0a363421a89df1a6618cc07e8c59011e02ec28b84e9066206540ce82f9001e046c20980251bfd008e70984210e62008c018c5e9044e0ba40a685731bfe1182012cd85170a281c5048b99183a234463780051ade01c46c6800f0016164464c8daf18b2100c1e28e271a3e011c170844f0d2a0b242ed80238d3636646cd8835051a21f443b83488037144c024400d801e04bc524400b801a002c50f802506be282c0078977114a0e74007894702560e7c02c8a0c801b003c006838914190036006877105a6003c097800b12ee2594011800b12f2006c00681a900621dc400781270c6228343c98059047a251a018ca0b02ce2832011ca0908a2008c505811f06aa269c1778a0c804729a402a81f88037003404d805114190036005800d00c2003c00d83891419006e502800f079e026c4b68111127e244406189dd13b225dc09782d300420ef421c801b06aa13d42c782cd06ce008c504810306de114427584ef15220234084401b801e28141de8439004225944bb897912da026c2098111127e0f3c1698a0b0abe041c11084ef06ca0d3416680a106ce006c04583c3017a1234064401b940a282425281ad042a06a423c8775009a072c0ad8032801b002c4f1800b12ca25dc4bc800f025e0b4c4898911070a12940d4858f013a027c2708479001a003c50284130236281c169809b129a027404f84e1080614a4175855f04420d7c1a682cd0286206c06f821b03f61dd4087807f09de034c071400d9416013c506400b80c2003c005800d04e62832006c00f0062027404f84e109ea0d5400d800b05a600345068483012a08fc17f82968063006c0058a0b001b003c097800d07122832006c00f024e283402c823d05661dc402a8a091492251c318800c8043003c203834e8037002c0078031013a13d404f84e1001e0b4c1aa8a05077a027c50684830042006c28d403194162814007800b024e28341c48059047a0acc2ad8a08804706a437783cb0821006e169800f05d600b4159823b141212943ce400b8136281c506894100161dc4327813700a2287c505855f133200d2005c00f141a0e2420582d3140a046c0fe800b004a008c02f8405086e027c4a3822f04d2034413d84951602053a005c00f141a026c169800b06aa08cc0258a08801728340078a0502360e245058059047a090c125855f1ade026c50385291a6607f46058941081637fc60e88d1173232641698daf1b0a2e14097899900360acc1c282a518de05e40d484a5159a1bbc1a681431a3e316423c84b3128e0db41b385bf0006210401c837508fe384c06789b908f6020c2ee86970502011c018882f056a002a028c00f140e25041c4864f026e1dc416983690a5228240d484a5046611e409783a714161224298855f0a02006c0aa835f059a050c07184ef0e120f842878a488097003c18f8915140e0d34166804a801738bc005404b916a081a024c5e10b61005e6c28465002e0ab414d40479ade02aa01fcd6f14162e145cc88d10801003e0078060806f282c4308078804b0b4c3174021883a034419140179a66173468f8840802334cc3198544801f026c0088a1f001e00940408011141a091c00b86dd11622714014803f1b5e009400780171bfe22c46b8801108ca2e1407e8b9911a202ec0a3813d0a5a307c1048a07106e09e464c87e108ce16541fe84410e52020450682470dba27142f8803718b231b41018ad500e2153c4ef81490aa2131c0108c0a807f00845024029810222c4099824507760cac19b8489012900861ca83bb066e12241e040178022287c0088a0d013e003c012835505961f044448017127e271410880210a7100663e0893f138a14e200bc0270aca0cac179400f81362e1407e8b9911a202ec0a3813d002e) (ReplayFast.packedGroup 6 0x307c205842f0c2e384c0108dff049211bc00e85ef05d2053424b8e2f105e24c46c6807106ea30c461986e30dbe06341bf879106c2105a00ec00f0816288c017401798b22e140028c09021631bc3e78a090006119469980fd011e145c502800b1b0a003c6d7806106aa026c64c84f5013a027c5cc8abb02521f842a4837b111e0db41b3858f11a2170c00b801d0006003c00f8003000a13d444782c3001628145348355001e061402a8a0d01d6102c2d0891100c5007e50381270096283200ecd7107fa15c44ef82f9030a00445038c1f056201c46c68931141a102c30b842f0042384c21080130e6200ec01185610ab224a400e848707ea007a011c00b0b1e1dc400d80430bbe118c2f782e9029a125c717882f1bfd007e4ce84c6802314a450283a7129a1dc400781850c9e01540758553141a102c4ea804307f213bc23581728007282c0018007800a281400589990dba26f4534898100aa23aa001c09b000a28140038a0700c2282468f88d11b5e36145c280fd18b2023c604810b0a2e32642a48d6f0fc2307c0ec831507fa117c6378d331732080c158804700e2363421a89df05f200145028061001e347c0058daf18de32646048c59141a10bc6ff8e13089e20bc0098731044e0ba40a685731c5e389c71488fd11f60fbc1f888e701aa000c01f40078136003c4a68005140a282c5348999000e26f436e855d06d228342178010800f36bc6c28b85000a30240858abb01fa31640478517140a188c16d83a909d2282c68f84d902fe35bc4688b9905da0ff422f8dff0e52003c506840b1a662104637812914122adc294894d001629a44cc87710b22193c2d580dd19320df44ef80070016164464c8a050c9e282c68f88d1001e36bc3118d6f0ee230246c28b85085e0f8c60e88690aea115c01c83b70d2a011c22785ef05d2053424b8e2f0bb61a6c27d824f01e61fa41ed40079c260924003890313b209bc1ed807501e6363449880130d361a5400f8c1d024e0132008c4c10b2e14c4212400780aa26642af87710b4226141e981f9124a24ac3de80a9096a163c0214005800e001450f8a0a800f00145058333000a282c0168a07004628345688247001e044400386dd08260b0c1aa86f3144610bc2c7809d127e13d4166861706da0d9c2468041002224444ec89dd114612142758a2d0866156449e815c8047001400386dd137a008a016c00514160ccc0168007141a001450587850a52253400782c306aa12742c78173059a2b4c2e9846b0ad2097c488858b116a130a016c007000a26f436e8023941a282c00786f3013a290430b8040803f31bc5048c59170a2e64468803880271cc40184007800a282c5068247170a03f462c808f001e0ccc5cc88d10176145c1618355069a0d9c1b6858f143e36bc6378a0908ca35c4209800b1b0a046c0308357013e02742598c9914de185c70985490fc20fdc0088013001e0014505809f141a027430b811b14de24fc1ab824705860d541a68367111e287c5048529000e08540b680250a8608fc3e18309061612143f981c50e4e05cc01e81cf0a05001e0028a0b001e104c1618355069a2834123809f013a185c0088a1f00c2282408d8a6f06ae0d9c1b6888f000e244447287c30ebe19b441680d115460192003cdaf000a35c46c28a0b08ca287c5c280fd18b2023c00783331732234405d851700c232642a483f70fc231bc3e781ef02a20ff42b889df0696307404f8a0d013a28242598e13023629bc209800b06ae091c1618355069a0d9c1b6888f1a66347c0b98067133a112c56a845900e201b46c680691262121421087170e62001c551803103560694416803b130619b417082bf136a26ac4d48c0b0cf61fa41d380868027281c60f8203106e08542148209023a26741fe8ad50ae201c44ef8d8d069624c42108731006200ec2638c0b0ee2004c1ab811b06da0b0c05b82fd041e06943364013812a228424280430e4e28b42f3820f040208ac0d581d10ad90046244823f0e71001604d8011001e001404f8a0d013a1a42002c00f023600140258a0c800b2e1407e8c5909d2023c5cc88d10176145c008806119321f842338d33001e002c0028daf13ba27644898911127e20dc08d89990abe104c6c28d6f003e26f42f886dd01160cdc2d5881718162aec098820d07fa117c01186dd127e14a43c280130c5206040c484330e7a2c3c05783d48047307c2be80711b1a10d44ef834b141a12447098107006a31b404480b108421cc40188d1f007d007e0088a09141a00d2008c00f000a0044489831e8023003c50680050022026408d804b13ba27644898a09140e14a44a689990abe163c04f809d003e185c5378c0b00b20a543b885ab10d215d4125823d114a0a94012887f0f4203c425e843c803f003c5068005002202647098daf0236012c6b78d1f11a22e6462c8a09170a30741048a0713c632640e38c6f03de106c01580bb0f9e03f4047851702c205f400f8d851b1a10d44ef84e90662065422f82f90092108439889dd13b2244c294894d1332157c209809f013a00b430b8a6f0d2a109c02c8299086e092c11e8025105a03c4551807703c600cc09c82d70682229449d815710fe117425e809680232834008800b000a003c08d804b1226281c294894d14d216ac2ba804c8023302c6c288d1173231645048b85183a))) (q (q (ReplayFast.packedGroup 4 0xdc277858f001900160018a0b140e20444cc89bb001e27ac4898941140a0e0409a8003141626644dd800f0702057c08d80050016092c02c838d128d002e0078003141620444cc89eb122226ec2af869f12b207fc19a850d0b150026503800300160024502400d9416000c00d82a90019002e503800b000d00361b985b28017003c15e80030b1e03ea003c003140e003c30789111416000c4dd89991022068c53d80810019001629d800e8007000c50f800f000a281c0938003141a06841c6838b128d0016505800718b22e140028c09021631bc3e78a0901fa023c28b800b00c232643f0807b001e36bc502864f0c46282c4cc855f1ade000c3b88d850b56283468f80dd013205fc709801d1206276413783db01e6004400b83f7153a30740ee83fd15aa1fb401589df1b1a24c4210809b05f21204009401d801e002c0028a0d0816266450285ab01ba0154534855f0ee21e541f981f907a61ef4492892b015222a4021858e802f003c2058237071a0e2c4a3401187b62814642846d09fa084c07a836509da13ca001c003002e001c6b88b8501fa316404780051812042c28b8a0506d2018464c87e10be22344007809b173204c454e83fd0ae23614232854907ee36bc4ef82f90b1e0b0c1aa82cd091a13d41b3836d013e002c04e8011141a) (ReplayFast.packedGroup 3 0x3619980048017281c0018a0d000a015c2c7805b1409002650680050906001c2838002800f000c002800f013a283427a804b0586027c186812d0c2e150a002c09b000a001c00780090876049c04f809d14de2832004c003141622c400a80451409001e0078005024e001c1538a0c800f282c00388110005001e00187c1001e00140938a0b0abe24fc5068389085e016412580071412002450580348013163c5028771003600241b98999140a1dc407f80028013282c4cc8638800f000c444802708a20062002c00f0006282c0048811133226ec506840b000e281c2af8941130227ac3738913122200143b8847d026e)) (q (ReplayFast.packedGroup 2 0x14b45038a0d00120014007842f005100065048a0d0006002400580810022000c5068007000212242834001801e00245068003001602044dd842f04ea03c40098a4900020092009c09d0026027c30b4013800626ec13a80f1000a0d54007824713020b5c1a68025061a18da008ca050006001c00282c300b9) (ReplayFast.packedGroup 0 0x24c0008a1f0009000600680030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808940400900000200000a000000004000000088024000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808940400900000200000a000000004000000088024000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808940400900000200000a000000004000000088024000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 74, 77, 87, 91, 122, 157, 159, 181, 204, 207, 218, 226, 228, 231, 235, 243] 0x808940400900000200000a000000004000000088024000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
