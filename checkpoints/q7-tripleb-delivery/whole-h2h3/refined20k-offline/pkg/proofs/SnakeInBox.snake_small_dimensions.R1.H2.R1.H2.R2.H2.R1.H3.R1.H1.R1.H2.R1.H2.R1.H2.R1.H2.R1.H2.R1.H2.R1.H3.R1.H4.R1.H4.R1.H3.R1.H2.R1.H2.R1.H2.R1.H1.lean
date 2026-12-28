import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xce595242)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239452865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbf57723a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6565234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd5da4246)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12789e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4f01e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd95ab248)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1942a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x122894)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3345688d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8569236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124898)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de39c578a7)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x202384688a1)) (.fork (leaf 0x11018f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x123896)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe05b9370)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6704e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121812)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1f5)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c728e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc05792f0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2b44e88d)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b806)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da394568a5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x116a2b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2dc4f897)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5702e)) (.fork (leaf 0x1111a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142854))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12581a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e18d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb155b2b4)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be33c4f88f)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd85a9248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb5563234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd4da2246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17a2ec4e89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe0dba372)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11d80a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcd593242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbfd782ee)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc4087f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdcdb224a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6d66234)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4346)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe25bd24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10d1df)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3545a895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcad8e240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227448821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12681c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd7da8248)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb4d62234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd45a1246)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb024a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0x130830))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x121892)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3344e88d)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb7d68236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d18f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11a804)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x123816)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10413f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b924c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5d03a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12589a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10f18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1288a0)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de33c5788f)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xd8daa248)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd55a3246)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12781e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239462865)) (.fork (leaf 0x13a2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11d88a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e440879)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4b81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1111d3)) (.fork (leaf 0xea1cc32835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39121fcce7d091639fa1fbce8d03b23a3a1f8cab306ad0fae5788760814b285451b401980320292087c10f0232067a1f4c5ab15b616a21f3ca330d2a2bb434943df947a07341ef42239996088c6664347868e28ea1efc47f08dd0f7651c82ef15460baa177c2ef14710f6e0ec84a087a328cc3b5867505210e4e2358a3c852328cc27689ad0d290a2e148828b03250e3e51a86450d610e360d486230ce2186a1c5c7d111590e2645a8afb11650e1e1928321115a27f451e4385916a2bec4594365892e119a1a1c8bd06850d6e1b5835106930cac1968192868f051c44b83439182067a198ca350d722ba4359432795361c6218fc9f513ca11ba18ec86f10e606520a3ca3b1126051c44b431b86460c7c0c9431786520c9c0c9431385ea0bec0cb42e59d563aea12ec25d1a590b8e12e8d2a85bf097469442d984ba349a164c25d1a49078e0f18c42858b078c62042c383c630fa15fc1e318790af60f18c3a8407080c61a42bb840630ca15cc20318610ade1018c2e856b080c6164207840e305a157c20718290aa61038c12854f081c60842a1840e303a14ac00b180d0a261298bb0850f094c5d7428584a62eb2141c25317550a061028b8e842f085c5bf427f842e2df2119c23316e109661198b6e83ff2d8412c81ff16a509f612c8b4e814728b405140939452024a13dc36306a109e631f86b684c71af4314869a84c317f42ff8a4884bf34fc3ea8d4084bb34840008d22834b069451a417f82fe1a72017c2cb005e0b4a120ca330d362b1434c4209970e2e24048c553012228ea103cc0b03523032101cc29185605563258155146907ee60c8a831835078e61b81bb187107862c58a3681d72fdc5fa8a7d1795035e5ef80ea8017002c5f88bdf03ba002c126825317e2035c5d08bb11786002c129820517e2035c5f98bd717b22f2c5df8baf04ba2e7a0eecbb514f62eda06bcbdf172e29c45cc400b84be035c1298bb3049a2e941208b95042e2e140f181e103f6080c10381dd00163ae475b8b148017002c59141dd83ba2cc2103c2071675080e1018b4883f707ec5ac41e183c22da20f1c20916ed035e129824d040a085c1198bc717922edc5d88ba117462e645c88b7f16e209840ff81e316a22d4c5a68b4101ae2cfa130cb6116ba173212fc253049a08145ed8bdd1796096c5e18bb1174609765c78b8714d62e2212dcbcb176a29dc5db425984b22cf40d08b3e84b3078c5a04253974e06ac5d4424d840a09045c94205849a094c10281ff03c62d8c5b28b5d16a22d4c5a68b41017e2cfa129c23316e5093610b8b8084830904119820916e9090610b8b8284672dac0018b6c842f2de40d18b7a841307841028b6683c307ec0f08b5683f7080c0fd8b468407081c1018b38840f081c1048eb71d6a2c4a104c00b1641081e0ee8b2e840b07840ff8b5483c307ec0f08b4483f7080c0fd8b368407080c1028eb51d662c42102c00b163d080e0ee8b2c83ff07840f18b4283c307ec0f08b3483f707ec0ff8eb31d622c3a0ffc00b163907ee0ee8b2a83c7078459981e303f63abc7568b0a83f7002c58c41e383ba2c9a0f0c1e103c63ac47578b0c83c7002c58d41e1965207765168b24801728a458b400980122b0c00541db80122b0400541d980122afc00541c780122af400541c380122ad4005400780122a7c0054005800a296400341bb800a295c00341ab800a29540034003800a294c00340018002294400141a98002293c00141a38002293400141a18002292c001419f945e28ac5224197945a28a45214195945628bc5204193945228b451f418d8016289c004418b8016289400441878016288c004417d80162884004417b8016287c00441679412002a0b2ca070015058e4ee800a82c3276c005415f93a2002a0aec7e9000d056e3f3800682b31f9400341578fc6001a0a3c7e1000d050e3ee8006827f1f6c00341318fb2001a094c7d7000d049e3d88002824b1eb400141238f52000a090c7a10015047e3328006823b198c003411b8cc2001a08cc65d000d045e32d8006822b195c00341138caa001a088c6190005043e2ba8006821b15cc00341058ae2001a081c56f000d04062b6800681ff14ec00140fd8a72000a07dc537000503e6297800681db14ac00340e98a52001a073c525000d0386291800681bf148400340dd89b2000a06dc4d70005036626a800281af134c00140bf89a2000a05ec007099e001205cc007099a001205bc0070996001205ac00709920012059c007098e0012058c007098a0012057c00309860002056c00309820002055c003097e0002054c003097a0002053c00309760002050c0030972000204cc49f0011025e1448004810f0a1c00240838502001203ec27f000901ee13e800480f3058c002407782ba0012039c15b000901c60ac800480df055c002406d82520002035c123000101a605c800480cf02d4002406581660012030c0b10009017e057800480a302ac002404f814e001201fc07d000100ce03b8000806301cc002402f80da0012016c069000900ae0188000805300bc0004027805a0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa0e2a28d1a84ff0b6413f85691a1509fe2a28d1884fb09f416180c318420ae213ec5371899096612c82bf056e0a9c60f42598a6e312a104c2830a6a082413f825904fa154a286c1a3013e1432296c1a30a8614f2295ca350d7a14aa291ca330d8214b226cc1a10a45122e0d4848a89af25944b384d909ad182e0e188d71235131e2c284c68c0b26844db899a84c7098c5194255852a0952237c5ad15a216ca235ca3d08de2acc23543eb87d628da05dc1ab017517fe3598a348bfb11bc51e446788ce28f2238c471147917b600387a48baf1ad451a45d58d6e28d22dec69d14650cce1998a3a8b6f00043d941c7838e277a0ecc1d9141512ce00287ea83b7076c2594579835615e22d2c8991475168e44a8a3a814715940514265800209922d0c897147504ae0d4812a866b0cd451d4339867228ea1c8c1c307210cde19b8a3a8b3b06ec333407f834601fa2cdc1a1006905a60dd816888b3071c22c41a7834e28d203ac00300e9060e0c18a328313062451945998352186a174c2e91471165e34c8a328aef1a6c51944b78d2a28ca178c2f1147111a61738a388553278451e428588d228f2119c1a30a7907763b08a368013002425b40c38552030c5ff8bf517ee17da061c577050a2f7c0ee828517be15dc061823317a22ee41418535041209fc12c855304fa2d2c52f8b4c83bb2f2c5e781dd0465030e5da80c3176d16566ea84c31bad06160c28a328b27032c06481928b231da42a885ae86e30dc44738352887713b421d40938122024a2c5cc7b0d8a31f21cdc39b032509e651a86bd04f1162651a833106321b040cf45538aa62d7a142c28517d10fe61fc8e828af70fe47404577850a2faa104c209171514d629a8b9a8063010c01882cc8aeb07ac54281ee8ae739944e28e668ae3364c17e8d948adf332c39d8ccc8adb37544618dd680fb0b2c03e82cc8ad71b4c0e2819f000a065a2b4cd07052a34122b3ccd919b6332c6668cbf153a32da28bc34f14ea0d62221c4431471136e169843f94ba0b3a1c0c355154e0d3a1b2ca39051a0dfc28b435d917e22ec524433f90e221d41b28a3c8613086410942ed86ba0de41ac416f888205bc20a4295946e1e42143c37f0702158c2f04281887e28f212dca350c92132a129c1410999093619f88c31475081e1768a38840b1a14343819484070e5c20e83cc83f7068426d41e38d0619ec0ca40d79b260c246ca400b83f6159c0f18203042e309c10382870502002c102824d04a6301c5fa8c09176a096c06b8bb717ee164c5c440d7971e2e8c06b8bb717ee2e642db40d797622e7c5d78bc517ae035c5f6428185022efc14a80eb17a50a1e14a80eb050e2f5c5f7800b1811159e29b8c5083f73194631856718a607ec62a4567842e308c15d82c5055f14dc6274217855e159c1428bef042e0a1c5ec4567980a0a145f48bdf18062fdc53f8bf4850b085c5ea8bd304b608ce0ff8bba842f07fc1408bc083ff0a142b38569042e08cc2a981fe8ad308245c645678a6a2e722a9ca390aa62d742858b5a8aa728d45ae806316b5151668980071a2915066a680051a9d14fe6ad829b1ab914ee700890f1c05120672e842f1cbd0fe61fc8e7f090239f21fcc3f9147914e674d81db1d390a2675180091d490a1e1408bc5051214d41268ba085030a1c29c8209050114e629a8b9e8a6f311451b8689188d14d65cb8565173114ce5fa8bf70c1618140cf453189c216aa297c1ab032d14b6273869c8a5718fc35a452991e623b4524452780020a4c134826489730db41b184b90b5d14964d3899a8a4715f427084da8a4326944cd451f871e065228ec89114750c6651a84cb02261aca187c319061e065a28dc06900ca07a2236c46d147914663c485e08a2f28e4189819700a60f7228ac925124e0652289c697146513fe2f284ff0a2317c40cf41cb8392072c0c9408785a600bc1ea83cd010e01e40cb450f948e091c10c821082a30544105450d839601fa284c3a9074e064a283ca3905e2243a282c86910d6067a280ca3b112e2bd444c44ff8bca04042f044fb86260b3227bc893147501ce105821100e613d610e819689e726b44d7826d0595136630386091491135e4b5896712ca25a40cf86010c06292226ace4312da3912269c8d911ba067a268c31305dd133e51d819f0a860d0c44c44cd83d229a40f644cb8d6228d2264cdb5111636da263c5470b55131637086dd1491130651b876b09810fe673e8e7f07f2279c51d44c391a623340cf44c1946e19a42bf878907d512fe2448332897b25bc4ba8a48897724b449581948973153451d42eb85d628e225acc81192d12a666582211999128e3e884a1916e2b5c458449f946e19a43b0449d913628ea24dc39707bd11261ca8448891f1f440ca448b8c4a186a232c86508c9121673681c71cdd11ce7218e4512f625f40cf44658bea246a231c19f0f76226a230caf113c1117e1a98aaf069d1176336899a88b736c46e144579c1a070c70744519d12114222ac39708d1114e51c844105d50fde1fb8e9288a30fdc748444f92ce2594524444d872a0ff2224c47d08e110fe2388a9708cd10d621a85e688771dac2bf85ac886b2b2c2f4442794661dac33a842194661a5c08b86948833120c0e6846c88231bc430d43ff890611b21feca3d092e0f7a1fdc6bf0d8629221f9ce4307e6)) (q (ReplayFast.packedGroup 6 0x28cc172804904111f6e6fb83751be91f6610b80c28e3f1c7c51d4439887210523ebc58b18a900e65198039083e1f4e09e81848287050c4af47338e6628d23e7c1950976191c1c647cd8072166a2f1c0e701f2178a3e4c5e701c217823e3c5f30bea29222acc5ef0ab217aa3e1ca3b04de154427b449d95a212723e0c5ef0ab2179a026c037009a166a1f4c77509da0fa23d9c27504c90dd61ba88f914751ec601e859a8287050c4ab45fb8bf617e452442a9923e0aa23d7c5630e610c0e181819684c728cc35e862904c62b242de407f813601fa3d6c6bd033d1eae71e867b0e5a1ea67258e4d07e638d471c47a78f6a16da12cc08f0f1906f663d81bd18f907fe2c58c69056d03ae0ff80eb04b11e966cd87a39ae2361a36dcc7b0db631f20dacc7b036a31f23cfc34309420e243e5879e8f430d0c250479f8ab6067a3cecc1b028230623cdca350c7e257c08e85d48f3323042ad88b28f2f38a471c475b8eb628d23cac7370b2d1e4615782888eaf28d412d86490ead1e3e6518caa8f1b04f40f344d39baa134c6eb4787827a0f4a3c0c2a5053e064a3bccdb71b751dce63d86cb18f91dc6697826f1a61041645b810511591d863df89468ebf332c3a48ccc8eb719244e1825b0eaf039c2ea474f8b3206523a5cdbf010337346ef407f810201fa3a1c05b0d2d09de13b82648e770d9c1a84739896e03b42bb473795c6144a399c9c304b51cbe71d8e4a849b09340cb472d8c2e14ec1fb857b055e1144144472b8e6e067a1aac35515520d42394ccab197d1c9e2a7889c8e4b13940ca47238bd62b5c2f2446394760d1c1a1854f08c51c8627485f10b611c7e1a1819f0f76169238ec5ef0ab6179a38bc48305091c5620f816e8e1f28ec3df89f309ed10ce21984148e1b23d427685510eea16aa374c4fd0bfe03e42f246e78bde152c2d744b986d617bc25c46e18ece127a36ec0c5018e064a361c3b7078a11c235cc423008a0b2a108c20f150e084235bc1950cf207ea35ac4e303f519e633e867903291ace0b881928d63135c2aa86a789ce11ba352c6730cde0652351c4e503f5053e099814f02551a861668aa105a11a76337848a8d3715342f785ae8d33248449181948aab25a44b5819e87371554296439987320e6a34bc039018e05b42cd4449889228f234aca3b090602241994419883228f20ebc1d703aa064a349c03d0d111a460a6812a87470e941d181928d1f28cc216813d03062a340c2468d835a06c40cb468b811e0cca344c26d085a0b2a30ac58d0465184e7138e3685b338746fc82d88c2337646f4456b9b7237222b4cd971b55097e12f8d828aa735b46c145459ada362229fc5450a7d150e6688ce48a833344675453d890232ea29ccca7197514de6538cc0857b0af464b428b851631ca287cc5918e50b261458c6c856f3164636427f84fe15a46cc427f84be15046c2425f84be09fc15b82c91a6d097e12f8d6e84ff143c13f861519f9143e258861319cd12c6242861119a5121624085531979120624085431951120615e853d1931119654b847b08ee143a15ec2a10a6e320a150c28b057a31ba145c2b50542316a01ac00f001a068402c828b0069070e47881c308c9104636581c10ad50aee33c892303521914313841084af12c412b41ff83fe0aea12cc1ff17ca096429c8bfc856b07fc15a848517cd0fe624083f88c33120430c46178c2e186233dce411ca119c671f8e508ccf390472746659c7e393a331ce231c6519867118e308cbf37c4171465d9ba6379232dcdd11bc919666e98de28caf37446f146559b623712329cd8f1b4519466c88da28c9f36446d2464d858635e212eccf104b9192e679825c8c7b332466e4637998e337231accc919bd18ce64f8cb28c63328465a400b8016323a162c00b19190aee5f282b483ff0aec0ff8bbc85772ee45e842899d2a0a22157ce951d31030e0618c7684fb030c63a400b8186002c63c421784fa3172061c631055e0b1415d80c3042e3092318c27d18c1186e13e8c5e85133a5c14443f79d160fda1fcce7b07f1186673c83f88af739dc2bd44819cb6120230bce59090114d672b85348a77395429a42e39bfe0b8a16fcdfd05bd115e6fd84570a76381a22bc4571c2515a66c0854184be35aa161cd3d05850afe69d82be857334e415c453f9a6a0ada12fc2c90a7e1504699825f1a8515062a08d508a7f14fc6af425d9a060972153cd01054d0a0e67f82828a8b33ec13f42c98c2a0b242a28cf90ad234222a2c5451a2d18566718613999e184665c8553994a150e64a853d98fe14de63582bd8542315a15acbfb04b10a8629c8537057a0ad460e8bf9054114de29b8c488a732f8c242cbb9179908265a6820885cb2d2c104428985ca0a2429c8ea085130a2475442e585ca121429c8e9e890b0a247534481890a39ac2408e62890b121473945358a6a39a42408e608a6b121473842e385c614ec70542e388ae385a16fc2df0a76382216fc4571c290b6616c853b1c090b6622b8e1085870b0c16c825f1a950b662a08d58858714fc6b342bf857e0b0c12f8d48858715046ab42bf8a7e359215cc2b9057e097c6a342bf8a82355215cc53f1ac50ade15b82b904be351215cc5411aa50ade29f8d6084bb097415b85691a210ade2a28d1e854f0b8c15385691a1d0a9e2a28d1c85070b7c14185691a19) (q (ReplayFast.packedGroup 6 0x392426a8e250c250c0e7218e4512fa204a06bcd931b2a035c18148cb8b7a2b242bb476d844207623b1c7630eda2922420c8411475231e2708194918700140cf48b98f5a18bc12048b7868620942ae8388915b07b40f4823d012216aa03cc07907a922ae2af85e0908321041a3463d8a0618f2434ca3b117a21a2454c5550f9625822abc21f0432291a296c5570a59052e10d814b041d14166c985051b29228e51c844700ba11a2450c6470b31033e06780cd05a110fe101813b087d22765088a368c1716c4562869a8c0f180c30546018c02181c239477199ee08f467a40c38ee2030c44d8c708187030c644489b98f631f46348a9318cd204e72188131c89112e2258a388d6b161c35a47ab827a1eaa44cca11146d079654a81e4912f158c3e4489594661d9c414449b893628f2449c58d0b1e06520d9ca3900ba0dfc23441af836606bc52340bb8a8e08ca02fc8ad160222ba027c05f00ce013c05d402f86c609b401748919b7e392c6e68e3b1bbe218c41c488f98aa143c5198c85190e06d463382b6911b254c71a488986da1682331c28d0cc5221e51a81e3099521fe3c2857f0bcd21f64e187ad0cda1aea43cca330d7a18ac2bb4877920a243c1a9486b8c92270c4ab477f8efe17cc2f548698f7a1272412c343033e1f2c45b47ef86d2291a331c36306b118f651a879304b516c62a685ef0b610cde51d833714da0ce231ac63d0c6a332c6668cc3153a32da086c5ad021a16aa1f5c3eb095e28f2172cbdf0fde03aa171c2e50cc50ae6171866285070a0c15c427d84fa32223b8c0c31915198e41286628587209471742bf857e1dc41618d7a906b0afc6bb4777857e35d216fcdef05bd05fe277817e8897270c2258a34847b08f43bb8a3288870f7422142e79472257c4ad89cd0faa0b9a3d9c0150f65145605685148d1728ec244868a8cbf28dc3c4865e903302cc40c46e18afe1df42f985e48c2b1b8451b45498de6152430a414f82d6053a2bec7f50af91f3e05787ce89b3140c26c4813880620d2400c81314751b7e36f8c7c8a1f186c28747ff90021ffc0ca4865947a142414242a9947a21c44fe82a890c737b416f4861925e24a41424319946a270c18c485f90e6157c1c4405b80b6166a3d9c3a30f65217627684ef0595216e4388a3c90b328cc27088288afb140c2be48578286067a28ac0a910de1f4428a48558f961d6c0cf4853873a0e7c0c947cf8156029c37687ce8cc30b94330450b85420af425a81b518cd0d061a0856d1475018e031850b1469013e027805103d5209e6ed8457904e37ac22b406989de0b3a033c06500d207aa02fc05f00ce07aa428c5af158a16c23d6c6c10f59184637c86f703290d066ea83411bad16de02f88508a2b14543dc85b685b3184416c485180ce07a2030c1e700c207b2427ccbf19a91fae51984ed0fd52136725853a89eb086c27a484b947a125c0e6846a909300ec16548478aaa257a335c4e103f5136633584d88e93332c3a48ccc908b107427d48358802065c4bd8834806301f401881969087377c7258ded1c760b7c41cc8251c59039651981711071038e07280e303cd21062a6819e887f10741478313087e021a229c05d08a520fe4b08ae912b520f63b58133146520ee3b485510b5520e651984231071110e17582ef08861f544ab4839808a061227dc28f09f520de09b81e6906b000c0cf48338fa216da107c21314de083a418c23903cd20be09b83cc905b1f2c458441786ce0c941aa41c5882e10ca0e0cc7b18fa07040e281968a2317bc288482b84da10741654097812e065a414ca330c5e269c25b4455947a11f422a406380c628e22c1c5830b5d1f6e13583ca8f5711fc101473b86361cea3cec48306651cb647888fb1491127651d849d0b4515ce2b987aa8cbf15fc0ee464d8ae61cb2172c7db0cbd0b6617287db05b1115e3ed84568c371e7430d453f8ee214fa15cc77105710afe3b882be85171dc4326427d8f3a09f210bc79d042d0826104879d0515030e3ce80c284bf08243ce877104bd14f63ce82090a7912163ce8209090909fe104879d0ee209fc6d542c984121e7416444b184121e742588ce4857b1e7410482bc85431e7410482a0856b1e7410482b481d71e7410480ea89031e741048481198118ce00586328c63002c31846178ae6185a1fcc57307f118662b986188a6b15cc29a453b8ae614ea331c2e50cc51986172866085bf1f6c16f42e38fb637cc171482785ca387a412c2e51c41208e2c2858703291a0e0a982128afb15f434186b4903712a466c4819816a13f427f480d9466148c27386c110191d263a68749033d0e463f38391148d204e2d18af30b410aa64f182a8902328cc2de880d95ca144a405ca33008a08e434747fd80761a823fdc2fb00820b423fcc2930532064a3fbc55d11611fc65fb85f717e91fbe5da8583176d0406460810111651fb651984e10fd71dd425b47e984121e7415084b5057a162c63447e785ee0be45234273862609cc17847e589f2137c0fd41ef811608740f742598912096236fcc7b036a1b7c51947e38ae2366a0afc15f02c2257a3f0c6f7146d1f7e1ac8355053e1b723ecc4af147a284451b42c5891228f419081cd08a9002e3ce82c50fbe319c3ee87d900151f7e13e800a8fbb06d462942e59c3224bc70d42098fba082427782e48fbb) (ReplayFast.packedGroup 6 0x1f5c15a47e39afe28e46b98d870fc504b60a2812c8da71ee427b46cb8d961b4c0cf49838a22206427e85eb95ae17aa4bac133025525c628885ae92db06ac189495981c203e42ff4717947a0c8438b494f8356067a483c651120e16ba025c94f06b100de01b804a8b8f170c28885c70631255e07085a88f2325cc4bc8a48824b049451b457b897a12ca228c5350c3215ec1fb84510f2125062b18a0100bd204e71a8e391025245e2bd845091c325044af4691887a1f9a23aca3d08ea12442fe450b891a27cc1e6412594220492192c69111c10ad615a89170a150976192869104b915ce34885728fd30ad448b87e88c9b1a443264569864a15a232ac3250ca9116e192845a8413245c104425f922e0ad412f453d922e0ad429e4485922e0ad424242c9922e0b22258c917056a12c215ec917056a0af2075c91701d512d615a84b489030ad448b84808c670ad4319400b856a002c64f8cb487ef1a441fb44518d2211424a8c3251b59253615a8c9c92870ad464d490b864a36ba278c03306a1133e27884cf05a513c647a84f10b551c3e47a870e82df1da42c8890b08dd04960928a3d065e1024205847f08e1049651c812502dd012e025859a88e328f42388a99050924fe2bf85110b69221e281888682df103c2058409081a101421c8a3d103624740b7493786a229e41ac44cf86ea24da1ebc63f12d605da162c035069105be2068409080a102c0b78a35147a103c225849b027a0b1423f81cd1036280c1eb828512da05dc41f81550c8a18fc3e5812b10460d240d08195099e08f43b5803d0309133e2a3893f11ea1efc26784e90b6a144249fc6b9007a0b2c2888914824b10142048a3d1472049428a881a8e571cd439549358aa21da42bf85110b661644485c049120f0dd416547ab826a04aa092c92b024a103420484050816103c21c844b0f552216500886a806b00f406580348f5728f424d813d08fe1eac50183d712da258202bc03d00ad206e09e847f07990d3e2c9834e8d730dac35c427f856a0c9448b8d7f04fd15062a082828ee30c4c350412d825a04aa348ce8514063a1a192cda7064a369c43a8da8864b28ec1928da88acf33142b3445388a628e2328c5af158e16ca318c1350d21115651d87bb12210ad664881cf192504fe65b8cc31035049e51e847d06420a12088ca3d095a0c8422a40fd8f9621ac6708a39024e221451e828d12160cbc65b8a370eaa1d745078a0d022203f44e18771017202d43e5883f0aaa38944b789751b8e04a444281271b6a24fc098813f1bae073c74384731c6a0ad43188907121e0dfc28187c70bc907ee2f2859f03f518c630d80c3192232743188da7014e39d451e8de71b2a328c254847f195e18dc1428cc311ca0e5c66c8e5319da239c15f86510952186c0618c9d194632bc6618cd919da239c3bb88351ad20a0c484893d19d2223c64d89308ca3194422d86570cc219943268e4b1c7620e44318ddf1b9a36fc6d78d9f1b1635fa485c13f02521272483ca3b06b20db44854771910a12bc51e41118252049c07e813f0ee2065408889c302851dc651d886f0939119e51e890708cd0b967238dcb1c72376c3b842b5922e0b941ab8bcb05690d5e1b58356910b049c51d813f025221c424e4127824e2bc451b4127946e1f643e5883f147a09b449f836308fa0c844b78975039e0a141cf839d129a1b7444280910f9620fc51e839d073e24d41b189c3028604444b7897501fa078436e80330ff2214c49481a1032a283c3a8812711ba250c2d785b3158e2522442c333125222144408a0f0ea223742c1494d86aa28e249ac7cb107e253449a8a3c929f0b6c169494d95e228da27dc04309f503f609f80fc929309b442980250595251641c8e3a926b02e405a855512f6107449a4943938610bc4cd866d085a28ca49fca13146d24f64d6845c840709b410146b382e61aca07ec7cb01f924ee2a1853e927309b449c404989de0124519493988fa0f5249bc0490b55056e2b582d8826304c40ad883e926b11f4136839707a924ce6658225199924c665184a91956213a0f7c47f03d9057609e81ee81ff0e5c23f80fe827f04fc0ae883e83df08e40f749298f9620fc0ae84a0924b0dfc060835286af0dfc060835692370cbc1a742a1922e2f7c3f882a092330ad448bcbb503c22eda0abccad197e235a094c12902ae20fa48ac3750b5d244e3bb8d8a922328ec47a890b8aa214723c3c47d072e115454c847081ff107c3c340fd81fe03f445849098fe61fd40ca4907957211b2481c6f10de60652115c31304561f9a47fc13b03d10ad615a87f091fb270c48e899a8b331a142cc417792ba2bec4af417582ea05dc1a4436186f20d841a948f982e605c41a448eb947a0e8442547ef86be1fba187cd93061e3652448c28319aa33a23b8c4571c510a9e324896280cb0ccc032833885071dc4141425d8ee218d4662825d19b20a2c6768653054e116c3bb86571b1619846cf86651b5e2244326453f8ee214fa473c771054d192e3b8864a91cb1dc412e425f8ee2097a13fc77104fd238e33f87890bfd238671a82c31c7615cc33d8e290c9a389426a8e4a80af032c02b859a91bb28dc50687c691b723d427685aa8f1f33642b3856f0f1d236663d86e318f9235e2548cd488f711ec0ed48d592ae2c144ac48cf8f26192439848139c8e)))) (q (q (ReplayFast.packedGroup 6 0x28f2318c8e31469129600887b288630e7c3184243894a090a11dc43104751a765188a368c8f1c3c51d460791de181a2a1c6f71246191c34e453f8a8614fa529c4bb14a52a0e4298a64950327ec3a3c74703b1179627e85e494b3280452c4a7f86420d9c1aa4a7d8f0a28c23c8c7911c8929be47a883b09c6240a22fca3d0e2e29bc22f4a7b9402191c3d74a79947a07342678a6094ef11fc14242719bbe371c6e6426584e2099253ac4cf00af0a6402b450d81121432192ce75064929ce0b6816b032512c6258853e86af0a341b583571566249202bc16d00ad1dbe3b78765089d18ee31d8e4292e725cc7224a718c82289a267c32d099d014610580510425267e01e885287e30db41f8899e899f0d244298630859f133c167442b99aa15020abc42b02ad29be1ce8592864b373c192430b861613d2192cddf10c60ae41928a6d88ae376c535cdc71b95289e1a18555144e067a534c5c503c5260e05a898284f70c8413d47b58f6a169251fc6eb147d299623e831708e1298e2aa896094c311fc429828494bf158c50087c10bce1f242aa817712c2190452ec7cb0a21296e6e38dcc94b31e6c37745eb8ab615e227fc5110bd613fa416ca010e560d0c4164a57810a1e3623f878c8e5f19943974a5584ee017a529c9090f6e0652528c85308e1293e25a853693cf372c6ef89e68a8714f42548542949b0c843314a4b8a06132a435ca010fa224ac4354a278f961ef4259474b9b3e20e4485874b10c5223e447894288f335c450e442b944e33521b7c39d0db9090e215847906de090c0ed4a45873e214c3c0869694870114216836b0ff20b52520ce25139528fe3b48a3195de077205dc0bb0329189e3df8627128d28be3e38650944f15bc65b49a5944e14fa297ce431c8a11cc20184010a5d26564d288fc8e8b1d142bc42259996333411289948c6305ac3184a2d8be211ca113cccb199a089c112831294570b0c71d4a2990a6049a513c9e10a85289642985268aa735a451c8d7f0ae2154a074c0e90b55288e1468a38944328d463481b50909287e62a8a33146a31a40da8a06943b361c4a84a1b8952335250cc22f02d10c261228308942f33b4473423b894a0da411d41ef827a07ba50ac0451309282e64289428823104463e49519b362542504c2610aa90c2e1858556940f0adc25a4a0583a2074c0c949f995de266a4fbc9a5123a2bbc4cd420d952a083231dc63b1c89279e4318ddb13cd27d66ef866110c6272a421cd9f0cae242c3308dbf0cca373442141eb83d22a040f549f1896a32b24f3c4570649278625a85388a3f35cc6c341e3946a078c28f49df8a7224ea4eecd9b12a236ea3f1c7e312a1276e3ab885693b331ec63e81c103561b2a421c8430c99275e6e58826850733a414149d5896a32b465f49d397962f7c3f8853c85a30a343f787e705a108ee11d847a93a314bc2aa47a58f4a25424e7c2d314c20b424e6c47f027a10b442983cc90af1e6c42b49cb8cca20e4397c72f0c9918ee2008403032d187e30f863b0b3118c60ea86309393156c1c4482f88fe20ba4e3c9f113da29224e2c5ed149127060ca85498abe15222b4c79f0f3202d4092425f84be15c42b449bb86de076a4dac36f148d11de24884770bf9215631689468aa7154c2b447b78f6e20ca377ca01146a215443546ed8dda1bbc0ca49af918220024c2c36b0595204e3de89468fef0d4c22f88888f8b1ed424e4787947a0c843c347a79996089c666459b8c8a0e32025c04b146e15fa2c4c0f90b51151e5088a3687fb38d471588131c720ff2277c4e708a317c4237443f8f8a1e9a206ca330cda269c43c404b8096284451b440b921e241428b412584f228d40cf84fd0b11012e0928a3300961dac51b43fd9c9a11421eac34307110b863e584a0809728f40e6804a82ff144423741318f7e1472094c8c10fed01a637c89ae8097102c2048a3d00960cbc23f84708097102c20483fd024a28cc4e28a350cda102c2048717147a10142258069024a28cc4e28a350cda102c20489bb147a1014206840f06ea23d442e82cb025228cc1ba885d0cda28f422589a7101a247425b8141147223d41ba82d30596012c16d899f004a0d240958155028a10fc0bb4129893611fc24c83cd07aa021c0a0817f0356148c1f386bd033e26141a1813080d301a42a3854d09de126c23f8499050a0f341ea8141026e148c1a481a109760d141a18131033d01a60928a33138a28d4336840b08121c5c51e8405081a103c22589c1093611fc24c8285079a0f540a081370a460a441a482e1130a0d141a185a50252067c0d58069147113be519866d134e21e4406891d033e1f2c4da41318f9625ec0948131096510fe18981ab0aa901a623f83cd027610fc18980690b550d1631f897d02ed0b8651984b710ba13bc1a282cf0b360b8451c49c1946619b44d3880d138127162208a38936b28f40cf855510d226d44b049c1923a2702424c36b109127062808343146625ac3158177022609024dfca13146d26ee5098a36937328cc36084e70a2526d624c848d0bf925b64b684429317319c4c58a3481d303a42d7437b86f60d7c1a947a59afe28e46b485710f4926ce1ba88e906a126be2b080ba935308f40ee498b8592262a4d1c3430a9a14024cfc37511d20d4a387c5510e1d265611381969323284451b498b896a) (q (ReplayFast.packedGroup 6 0x153447a85ef120b13b43b585b48c9702e405880b70c9516062c0890508691ade0ca85030d6d09f613e8c7b0186085c62a8c53152231f24ddcaad1465026e00a809a8e9f029c3a7417f82fe28ca408ca3b11ea26ea188c81114650af61888a3a82af0af40ab4ac1958228f2530ca61147929f60f08a7c95d70284575493d872e24bc4e1893c950b2a1451b43ff87fe28f2544ca891479260e4c18a3a935f26bc51d4acd942628da3dbc86f0f6d11862308a3c911f243c5664743854a1d0a425c84b147901a643980688a9321cc2a4424d849a37520ffc1ff111d2bee1b1869295f312b414b8620803b007400b81bc95ef008c00f81bc8b5f19b429242f18be616ba016c2f1005a11a257ac555033e1f2c41f436580862bd2039c14b15be01cc1b248798ed621e242ec3b310b92bd617d86a093df06ec2ca49e98c5609024c5c9e913de2922458c98b1161299e18988c594720bbc53382f08387231448081c295e70e5c38a4af1946626b427684268d4708140ca890911261a8a576c0b90bd11b8e3718512849b375c1a0824c915302e405a89c3115117a6288819f0ab617a228cc5030b1e14623f5ca330ed6217425b468b947609b434541e99466188c3f5408d811a07a2575c7f5040a1ad254aca3b09060c841994a8d952a28da3e9ca33047204f43e98a8d03052ba654681a69147269c0228a3285d328e4223805d05d2228a406ca330ed619a44064879946619a443c4ae7953a28da0f5c313045202340f54a079c9638ec41c886314d637822d6c46f0b6616b4048837506651a063408a369163319c51a8a3318a6162c50345079166141c45848c991922344524431581220cca186c04109e90b3e26d82ce8457086c10e822b061a0c540cb44fb8846005c00d84fa85ff0bfc2ab478b8ef61e2c1ae4aa5846a07b23a7c6450e9d1e3e11c84f5009e04e42664393872628f2174caa505d11b16655813f198a1e3a240c1550c92082a0dbc6c5036e28d20abc9190c3631c45058cad0902055c50d4263946619a41314ae589da26c434f4ae3947a11fc1ca82849297252c71a439b8736067a04dc1cb09ea026a258ccb709611e463c88e4295c302144184ab591ea131a0e0c30708b106f663d8c7d038228cc2c58a35037a2ad2415c36310551f4e3e98a32807328cc11c803893bf328c65b84a913bd286e48c861b18e2282c15b84b51436328c24284a90a812b7e00b801b003a0d9256cc90f06fe1c7256ac6b3084610521c9c497072516a647a84ed0b51129e46c852e890f2a7c027441b8836129c11f8486906304f44184ad189da144a567c375126d294e09b84cc879b0c74529407980f20f32566c7d508d11aa614a86a895930d241a74ac788b6195a114c2f505f608a2128c2510011026e04d8210860b13d41828556958b1b741a84ac38db623640cf49218ece18bc2bb42318376289a114c2310451141e3ea85068d73248435c45978d82165a55ecabd142228f2556c8bf15592b065028a76957b28441cb8abd02ea0a8c54e8441083a105255fca0102512af654e847f08e106ce3ea81b295770bf417542e186860b840cf417f8afe1dac210817e8fdb1fb40ca417f8ed605fa027c4f5009e065a0fec1f503fa07b255bc4cd03d2024446d4201840207e42664ab5836e065a558c05505d52ab645d834309d62ab23d0c7d50f410c4623183430621270618e89c08d53055435481a4846308c41168196829f07440a74aaf8fba282a408c4e708de03e44084aad898a144a555c4e108dd07760e781dc809f022c0274a0992ca259c50445e180c601742f042078faa081a341c4970d052a9e655884f909e0a0a0ffc50f141607fc4914aa3846e07c254fc21b153d25ce4b98e42869f0dfc1a74a9f8276133254ec4af142228f254dccd511cd25764b08aeb12b9249e3bb8926953303b42374a9789d217c42d64a8b8b0e2a2a54ac57f0e1d077e0ef818492232c0448849d39b3e1952410cbcb17be274c3f8856f927615bc45a463d8c7a28d2282c7bf1041035e06b81ab0a0926ee4dd8840943b28e46bf85711439192e2a6864a8a43242429046d186861b441ae49bb8f7612723e9c2390fa5121e24389ba93cb12344f28470935f27cc4c1c54f135d1d96059898285bf376c16f45af8eca16ba525ca350f12292a549c8351b151c9e460872684b728d43c1867d0a06096a3a7c6790e9d12664fe849907fd1ae63dc8832855f0a5c35c41438c92050a144c2af051128a62c9803514512a3e51b86eb0f060772363c6c70d922922545c8f509c620ea544c71715760ffa543cabb05092a163b4865e94cb03ac15b49279b1618e66cf89428c430c841b1893687ff0c841ff447988f236ea2ccc9270dee188431c85989437328c6558537143528fe6e78dde90970e5423f884a916b328c24284a912750c4656985a48617230445a422b8aae0c441854229845608a43f34073813a01ca034c58500d128c618983dc8823104463d46cb98f61b2c63e4109813a04240834a2986fe242e1a4838091d313f42ff464b833e0d0c2bc43f191d20fc230fc92d0de2187a15fc64b057d239647282be8517192c14543f791ca0a2a157c3f7055d19564858654929b242c6e04943921636fa13ec27d1299030e061894c91cf33bc4734923990e250a471ca2914791ece5328a3c8e1f28fc51b447788ee) (ReplayFast.packedGroup 6 0x32bc31a446594760c840ef4453892a155a1b9c48506e5113e191850c882b232c51943fd81be255a1f2ca35071e19142ea80e710ad0f6e20f86b308290f660e68a9e82f71dec0bd4399873e20ba1b9c56f09610cf651a89c3071d0cee05b80b1116d0bde30f8194858300540068a0515c10ade3598398854b28dc33c8a8482fb05f4227413193e604c2141c86f0945011e0238045096d093e28187890e450436276810c848f06d451a424190f628f2107c7690aa224fa0efca3b06e61a2a0c6c79b0dd2067a0c5c01504d227320c3c91d0a4905ee0c6818b030e05ec35f87630bd906964b281c6811328ec04484be830b0cf419d81ae82970ea44ba410b8bc613f435d40f7914e20fa078ca33015202844d884e51559027651989a7048101ce19788710509019e57481a480b308f451b876900b228f451c81cd05f60bd427a81ee80b307fc1528bcb1232186c0618cb1027e32dc51b87691262239c0058635057e28c451c85711afe338414188351b16367c32a8dc714262a7451e837f149a28ec2b686571b6a250c6e68ddf07ca218c15c823d00b238d43a981cd0ed62b7473a806700e608842f5809d146e284c54e8a3d14720dfc5268a3b0ed208f4152876b18aa0f946e38ce1196e07fc498828300b20a342b685711afe2f2c48c861b018632c409f88e7106a362c6cf8db5128637346ef8863001618d415f8a310caa195c15c806700e608842f58e351cea108c2298a3518ce104415b84b513be1f8c6dd8dcb1bb6115c1618e3b0cf60ff416c856b0aa603dc2118a39051a0dfc51e80cb01e203241758509081e012c08582c103bd03de1c08353065623e416381851451027672983251b7611fc09e83030f4a1f8c0f3872f11ea277c0488839143e1c84712891d162222644ca4073947a07340f74067947a073410e81ee80b32a7451c8a3d039a125c0a58a1306fe08ec1468adf013a019c1bf80f100b203dc1c081510691019e1ee82f505ee0c4c03984f50bfa019c123824f041e1f9c1ec83da87c728f424b8a9d039a0ffa17bc4971472073417c82f705ea1194127807281eb0f8c07a4a319afe28e42b8865287cb379c5098a3681eb0f94234409d947203d404e8a309133200c51343018bba177c2654151892e0542152ca37054a2a7451b42a59426249451c410b947a12b40e682850bfa23e458d834880a7042c029810683ff07fc62a876b146d0a7e18082fe83ff07fc3b48a3683ff28e40ff89191796226451e8a3701d62f7c14f8ab31426249214fca37153a07fc0758bdf06fe24645e58899147a28dc14f81ff01d62f7c1bf891917960a945098516853f295c502829f1426145a52bc1ff12322f2c44c8a3d165228cc11e8a5714c12ca63b58a36924b0dac146892480fb0114211836b052e01f250cca3518ce162c59049ef8d8a285a464c3bf078a2612244c4890a711a564f7824c874b23246ea4329885a19d451941ad94760ca434a414f874a053a09cc1ad02722862593c36715892c9623f83950bf9193e3278d7f1b152c8e48c82b68a17142c2d24b1782a62c5a285c26f0a15242e02b890a90871ddc3298d8b08b6210a2aeca010ab9235e46b8282964331c45054b1f86d62b121d6c3ad1c852c7651b8789093d2b4651b87850d3926f66618cd88dab26b456846cf98f631f436786d5149120f648e89c312bd1b2631f89bd0d921aea0c2c83d0309253e46c894e962713b42d645b58aa216d2504cc69146a28cc62a8b1292bb144458742a793860a9a396c55512b917e63968a9682fb05f42fc8a088bcb155450485e493930d0c4e4819e961f1da45874b1b92ea04cc0fe4b17962e28d2133c26714651cae5088a3c8abb067c395855d0e612c66320895b92d624744ad4b17888e069243cca350c7e292a3d7c7850f5d1abe43c8a328d571d9435786ab0aaa05da558c6af0d5605da139ca390626111c55882728bd715342f548a58896081a41fc8a5107d179e2fa89010bcd15063c487648a7b14f42548540957301242d64949947609b455c8949007e2c560198332919323246eb4b13836a286a588c9c307ad13a62f884e90b59299e51c828d14cd2c3e2a58650961b280c4fe85fc920f0dcc02286888883107422084148cdf1fa448341e9946619bc0f44b0b883a012c20a426789da12da132c26704c917ae2f788c10bd52b6e05c80b5017a2804170493390e221d453b459b8de224b42cd487f923a18bc4f98ada906f11fc41b47b18fd21a8221cc90f0ac621fa1d0c3a10871045e08b811b0e311e9e3178aac853b1e9c499417382e60a743d843e7828204f41f34b09940627f42334adb8f7a25a44a345a98e1a1dd42a88adb0b5124ce3a480031266065a583ca3509fa1b0419847b792561eda582c1cd0999117620e89c308b9253e36d894f03792c0e5098a3695ff0d4c487894088bb10b4217845d14651e56519866d0f5a1e5221cc423051e10e201bc2ab006d2a1e14b8ad48733064c1cc87aa872728f423e8395072509ce1398196940f28d44e182788c9b36ec6e7865d0cc21994503864c841b0834105446d947a2a1c236450591ea13b44d8850495fb18043c84aad94661a9425b48b19406126a415c29710551fa602485b284b308e412c404d809a064a244c91911610236244808c856b1fa415a8a3294ef29dc51e4889911209bc1654a918afe))) (q (ReplayFast.packedGroup 6 0xc2115ca11147906de33f8675036d088e3cc812483cf28ec4f9891d0fa61d0c4d3862f0ece251c39c81db92d615540e5c3430a9e213a0dbc80b146902161b580cf051a06e4165826d147609a41db83c9077a09bc4648103022e072c26689f3036e02140f8823f046e284451e81df08d506de0c981b7047a1d9c0f88a330306022c01881bf03b506de26682fb05ea0dac0db823903e2022c189814502d206fc0ed41b7923a28cc4d3862f060a1ce44a381b713a1077e24881de83b71f64508847503b628f423581df892a1f9a0dcc1b908fe284451e41b9809201145198675112a228c1b580cf051a040c08b803b05f60bd40dc8141027604dc25b81df047a013c0e781cd055106e60248045146619d444a836b019e0a340818b05142228f208bc4db059a1ff41e283c904d2011402481cb1466133433a88948207086c10e831309b60b34135830c819f0ecc1df83c3078210a42128103022e133410f821903722844235849508a628e414682d1019e079c0698222819f10a4115828d019e088e2578a1306c106e65088a3c822f07345088a3c82071afc0818547039a28f2081c3b302061bd408b89f314762a740934117953a040c20e8329085a28cc4d38a3906d618bc3b38047051a1a8417a8d7f1ad212c42b88653085210941d983bf0dea11ac24a83c109220b441118895060a03b43fd86951b8e125c50186eb196e39d462982170776390c729812708e228ec6da832f08b6195c08b834d0182379c6708bdf01d61c2450b89130c7237341928ddf1b76218c3d282b9112206e471a887f148106e665f894f13e2299463486af0b4e210208bc32f123a269c51c828d01da18bc1b581170de61bc448e80d90ffe240c1a987b9121e251c4b5879e822f266c28a8a1311fa112c4818353146a068416e824503720d240a681a682070ca421688951466269c18280ed0ece2474212842907820f0c1dd83bf07662a745088a330c5e011c1b5846b024e11c423a849514760cac19789f30206045c0488a3905a2086455141038686204c0d5854f064e1c641a381030712243c46f8a39051a1a843fb83130dba06de0db814502d1204e0cf85551025010602086a0914f293c254889090f72f7c3f882c890df282c3ee80ea90af27843ee85388617156c185476193621d82427ca3b13e6168a368c05d09951b1e45f86c70da105460ea81508cfb28d433e8a4a8b3b28cc4d8859c8a630dd41a3430790461dac2984305924228ca17fc2ff060e13d217fc2ff06091c263a9813e8c8b2c8c4f0459d89ca19121e9c2210b390f3e1e98aa1079d025e49c8079012d17b665b84a9197e2a6a156c9f1109d07fe50981fe81d703ac5058923113629920ffca3919c217b451e835717be0c6c42b8c6918ce21bc1568857113617b451e8a3906ae2f7c38485ed147a28e41ab885718d2319c0ff8ce117be0c6c29b863511ca285c54e836b18a631543b3866910f61d0c0f084cf06a921ee5478cb7095226f2384c0eb14150ab608f82ad0dd61c2425f486f90ae226c6348ce10bda28f451c835717be0c6c5198c530cd203ac505811f0dd62a1242bc5ed147a28e41ab8bdf063631c442b886f1416248c0da887a90df215c0ff8ce10bda28f451c835717be0c6c29b863511ca285c2b3886f0bda28f451c835719c22f7c18d811f0f0a1bac3b3857f0d3921be5198c5510dd21ee6298a6490df06d453289f0855b33842f68a3d14720d5c5ef831b023e1e143758a9d051a12c46b487430d3a29f42c7858d055a0d6c0d483cc90af33842f68a3d14720d5c5ef831b146a20fc08f86eb0cfe2a1241fc31b18e2248c50c8c5514c907fe2f68a3d14720d5c5ef831b0ea620fc2f68a3d14720d5c5ef831b0ea612c46b48c6918ce07fc2bf846510161a7c58e857d120520fe6388a0b124629946298c55036a2862323c5e31475091e33c89f118aa162c1238c528bc71efc4f989110c8d15be319856e855b0dac51d808f04f60ab454a411f8a6e1d4c31a813f0bc5047631f895f12ee047408f87c7138906360c68a348d571ab435542098636082241acda1128520be6d0894c8cab368432a482d9b3e2532327c8350c9d1ede41a8d8c8eef1ddc32747a78eee36323bdccd711cd09f613e8cae8ec709f4658400b84fa002a061c0c3195d1d4e0618cb08a6f030c00542b5856a14da29cc2b50a7119e615a8cac8a1f2464287461b9232186a075c0eb0a1d078e51a80a7015e02ac4e181e28c5326c433c453d816e18a20abc1570a791d3e39a882c88830a3c22046b791261ada04dc017013505c6057874e826304c451d414b82e2052a390ca13146d1ba65928a3c88730dfc21c46bf942228f235dca11147914b6439852c889f032422746b9942228da0c5c011031500de06580368d3f1fcc3db468b81522baa33dc86f0d7119e631785550f7e27cc4a3420f91ea28cc57884ed041d18a63d686290d3d191651987670f4d17b65088a368adf18d42b745e3942e23922b7c9ef11c9130665b84a90c6d0c6e075861a83bf28ec18d81de896328e467083f70982002c2588635195e328c51b87851519130651b80c304fa085c30d8c6918aa03ac5ef84c1147a284c1ab4525996e12a44de450d94060c7a25fc5631402233a25ac26b09b512c665b800b095218da143c28706a5128e51b87851519121613e8ca30016) (q (ReplayFast.packedGroup 6 0x1ab463485db063631c4437816d073e26fc0d6800b0ec618d46b485db06361c241458cb71b6e394c5198c530a8e39d46708a170eee116c51d832106c61fe46f383951c6a0e7c1ce8db71ad2371c51c8d7f0ae20d5414689130dba00cc4a486391796214c1d58dcd004a390c35082fb02dd115e51d832106c60d54146894882df1974330864d0e5e1e9441c88631bbe37546eb8695119a02cc46c853302ad05b60148a3b08fa0c8435c847080db2a4c35740298f0a28e42b88d7f02de15b471281751ca635a46e386ad18d2002c2ed831b18e221bc3b18635052a018c384828b0ca600a4216816b02da054c67087211c6a285c6f38a1112260a341a48e7513a615fc32b866108fe11c434b40299afe28e42b886ad18d2002c2ed831b18e221bc3b186351ad21c241458653196e15b471281751ca6371c5198c5314ca115c1ca8e35142239d401489bf1bce0c846da845b19c2195c50b866112260a7431c8cbf1b9a27c46ef801d11b2218c29789ca8053115c1ca8a111cea0e740b7806d18a628cc6bf8a390ae21ab4634800b0bb60c6c638886f0ec618d46b487090516194c65b856d0aa238940ba8e531b8e1da44df8de70afe0a343f885c10bb21744428802919c21b740eb8a17179613bc2d98b09122619e405f805f13a632fc3e886571382198430f829d0fda1e7a22bc6ad18d2176c6298a65146635fc51c857100160c6c638886f0ec618d46b487090516194c65b856d1c4a05d47298dc7142239d42c189bf1bce0c846da845b19c2195c50b8661122618e46e68ddf10c620e42b98e2908ae376c6e58dbb0f4a12a442588911c6a32fc39784a713e1160e23f8470894f0074253438d9ae2210212ecacf0b5505be3c2825d085a15b471281751ca635a46e386ad18d2002c2ed831b18e221bc3b186350e120a2c5098a110eb2379c73a8ce1142e1ddc1c683951c6a28e46bf8571051a244c4e985c10cae05bc33085828d2f17040b78583875a09b43978db50e95132665f829c871b018c35685db18d20c6c638886f1b8e05d4729856d04ba32dc5088a131bce33843848a1700161d8c31a8d6905161ddc73a81b51c4a0a5451c8d7f0ae22c5c146891313a6195c330847f08e2133c1908697053a2f2c156ccbf0fe20b244f8429d9c6a36d47128dc7122618e46e68ddf0f3a218c4a888391b0e1cbc6b88e431c8a2244200897b053909763c282ad072a284473a8e35073e0e744978c53146615b471281751ca635a46e386ad18d2002c2ed831b18e221bc3b186350e120a2c5098a0f141a1d646f38ce1142e1ddc51c8d7f0ae2244c4e986570cc2097419783211b6a18e46e6877d0bb217446ef838910c622ec41c86be84bb0a342b88de7142239d42b685511c4a35a46e386ad18d2176c18d8c7110de1d8c005876900c61df43f885c10bb2174442886dd0b062f2c3f485b306ea23bc33c80bf06b21a843c882db044e1aa412e838d099222fa428c35113660dac42842ad8f0a1ab463485db18a62994519856d1c4a05d47298d691b8e002c18d8c7110de1d8c31a829500c632dc384828b1426379c5088e7519c2285c3bb8a391afe15c458b891313a638d432b866108fe11c41908db50c7237346ef879d10c61e9441c872f1c863914200897b053a253c15644138f4a1e721adc08506b505d625688a3082605d4508847f08e122fe18e83888a27039c06f851291470f0c51c4103947609b423e833900ca040a340c9f10d01226e4f88a4e8fdb22042c846a594661a943f646d98db20e92082c10514c51ffe07087fe8bb7176c5ef48978a920f320b7ca1502dd054e0a9844700cd21fe5088a3c90831edc10144b591ea12d22fcce431c8a25cc23989790bf120fe04887f88c9b36dc32643f587ea291a40dc0e1103520d646a8e249037037c25a47ff81be16ca19cca3b04da11f419c47f9947609b423e8332835b28ec1b1826d035a214c3fc8afa8ff7214c4f247d38c4605c2183c555128d00e651981930d6600e2053c0a701520c1a3d3cbcb0fe208223ceca3b1b6a15b46dd89e68e7732dc25489a48da312b43c3460988fe121a300c60108e618243c846bf8f221cba357c5710c711a362548aa68d0332fc2dac4a91121145665188a68a1f09b416a41b1811e1e7203ac76b162501560d8805500e913de6b887a6896b1da42da4441847a07ba20fc47d08e10f2603186d0878b078424f43c3872e11021e0c195040a2282131ca330ece098a1dfca370dea2a121dec37506c613da0c4cd730a8901c620f881a80df01c4037818887771e1444b434d8a721fc20bcc1790d0228d2194c57114710c360f8865485a3031439d42cb832e0c4c02042a98306286462a404186d60102122c58b048729944f0422b843623fa111cc67107d080e41a81f19afe361a0f3c2f5096906fe2bf860a837328d43c48669024906de0a0862f08fa080a0c2c26b139d060e2878a0b1246226c591406780ce28d208bcc6914c9040e0c2868c810b0a3451c40739406125c4b04031836e0dac067828d03720b2c1368a3b0062073c0e682a880630214063836b019e0a340dc82cb04da28ec1db83c904de23240818117123a13344f9822b142211ac5018031134e18bc4a38969030612bc039418383ce28d43ec8a1313860d4c4878789044500c61b5828d020628cc11c824303e2060c0ef808b037e) (ReplayFast.packedGroup 6 0x36c6298abd1ca6060c2ee85d30712230423980e6819f0cbc06f8a3b0ed200945088a391afe045c4f988691b8e0a3455e8e5319c21a741c0836b019e04145198675134e18bc414816b0fd50e0648e8bdf06361fc451c85711afe037c51d856d142232dc2a88db51426379c6b4876917961ffc3d3874910de1c2408f8a170ca6244c22d86390cae0c946dd87a5112232fc33c8c530dfa06d42f584570d5631a20b5c5a70f85045e5ef831b1b8e15c473a80df147615b465b85511b6a284c6f38d691c6a00943b48e2519c22af4729816b03fe194c22d86570cc204145198c5301d61c240d68a171c86391414e897b0802010465f894f0a5e27c43b2811682d70c6c2b8828d1ad238d43ff87a710de06b4297847305f612e42f787b080830a3417d8040820b1d0c26741038f72040a073cce10359036e2188a73145103563b4802501ce05ac670869d01be28ec51c8bdf004a1da45098551051a0e0438e891d0d5631a43f88a39051a037c51d8a110ed2009407085511612036c3ff881b1366031406a80c710a6232423840db81be28ec2b68db5147215c46bf831b0a6e31c443787530c6a35a4384828b0ca6116c50b89130c7219646e38dcd1bbe284c6f388630572284473a8cb70ed2041406d8859036a115c65f85b5076e1e94729879c820b155437889f3123a240c18e87d10cf61ee441281050c5a26044a3416b81ce28e414680df1476284473a8769004a03842a88e251612338434e816b0ffe206c4d980c5018e214c23f847082d7284c51c828d17be0fbc6e380250ed2037c51d855107021c7418d85711afe15b46da8de71ad238d41e180df147628e455e8e531b8e2f7c18d8571051a35fc2b68db51426379c6b48e35004a1c7423981ad10de31c43d38c6906d6140c23986f11b8e0c6c29b856d196e379c71a8903063a0004412875f0c6e0fdc329845b0cae1984397883910c6377c6e686391226285c38480eb10de314c3d3816b15890f0e23983c30891115e4f882c900622f2a224ce5303590fbe075886f18a61e9c218842d06d628541348ac48703243c2e183590a2e24520d6c709023e285c42140e7947228443b4802501c2284c1bf83810192032c53040df81ce2a7406f40e7942228f206fc32106c6284c06f81e106aa28e206fc0df004a1c3a06fc57f01be284451e40e1839e1a7206fca9d0ed2009434e86f501be1b4472940df94720a34509827b0ed2009434e86f5039e0d8c07083ef01bd038651c8a13004a293456c87690d3a1bd40e783ef08e628e414687f119c20c841b18e35146619d407089a70c5e06b2070ca390ae235fc146862117be0c6c62980eb023e194c6b48753027e285c48989d31cea0c8465b8de71c4a049c1ce839f164e2f2c33c8cbf0b6a1e944168a5b0c9a19742b689f481bf037c07380e10ed228cc33a85130b7a10bc27986ff04da035433743ef851a2934487832106c61da4344842d161205bc48381270092115c2dc883b1102222c45943b7854612b45794333997e16d2012c75500490c5651d881d06c609b418a85aa8207076c4a3409794760d8c0814079947611f4216826d06c60ce4014828d00f20c4c04b804305a90a5651d88f504de24443e14153903e20ea03acdb70c71019e4a8882e804b33845098de70eb228345078a9d142239d451e8d7f147200946e385db0d5a31a418d8c7110de0a54031877d0b821e142ec8cb70e12047c50b8a3100ea06d40a983ef147200945088a9d14261d642e08075147a0c84033874314fe0314193406780c60a5435687851472371c0128d7f14222a745098a0f141a2bbc3ac877d0b8233842ed831b18d231c44378709142e047c5188075036a32dc3f88de70ed22f2c5878651059215444f88db7197e116c2da8a930d5e373403387690ca215440488a3d064211f423883b706c60cca033c65d0fe231a45e582c9036a0c6c638886f13e232fc2da8a3d064228e40a98e351cea3894368847d0bf21984729847100ce193449788630fc6377c29f83a518aa1814403843a87df28ec6da855111ea15b440d85e3096a116c48286571c4a31543308a6513e232fc2da8a930d5e37346ef886310720fbc72982a315e50fbe51d8e350e5e11cc3c888150c0d01d651e8a3309da12d451d832108fa11c41ce839f070613b425a8a3b04da01d21c1c6dd14fd019e73a8e2510721cbc71a844708920fbc0334327947a11f452842ad8f9622ba012c025142228f2012ca9d004a1e1212ec57f04b905d60d089c0804b1ab4634800b0bb60c6c638886f0ec618d46b487090516284c6f3802502ea394c6e3829500c628e46bf85710ca60e0c51d8db50ada116c32b8a111cea338450b89130c7237346ef886305720c9c0da81530f3a1e9451c8cb70bb631a4254803111222f2c15643279b8e35fc3568c690016176c18d8c7110de1d8c31a8d690e120a2c51c85710ca60e0c6da845b147615b432b8ce1142e244c31c8dcd1bbe284c6f388630572284473a802513e6154465b81751ca60a543b48a3318a618bc19381cd0d061e743f880310f4a2f2c2da8679197d0e0e51c828d0ed215fc2e0816f14222bbc51c828d06420d8c0128a33134e18bc0d642518db216520d6c26d08fa1fac1d9847082df0c841b1826d08fa241c55c868882db124c1c18250805309b423e8064804b1e140148e2502ea))))) (q (q (q (ReplayFast.packedGroup 6 0xcca1fcce25082e1ea429d833305120fe4255c67108420fcc71a44a79c52105a224c6131c910b0e1618666884320e43334417907238f2209cdcf1bc10fbe6e6865a878314dc31b43838c6618da1c0c5370c690dc673a861686b739d430c43339cea245a119c09104650bfe25d83c083b7076c51d42d791761b1a168c01305a10af605e853c856b284451b4029805228ea0b6c4ab02d906c60d88a3a853f02842ce429d853e0bfa04dc00d013505c6055817083d3161c25341bd8da228f20d6c1610569052e0e8814a80db01b451c4161830619e2082c6d5146500c60188a11147900c6257803081bf06f406d4031806228cc51c81050e8610c41b5835b08921f7c062839d0a4e0b5c2188085148609a458f40319b8e131471a8465142239d42a4856d1bce00c4712876714722af472981e91ad201041b581ff06ae0a342b88bdf06360af41908875020a36d462980eb06660584378892d0f9e1f4c3848c6919c2299450b8d7f0eee244c06f845b0c72236432b8dcd01b6198420941618062389423284c51c6a1d9c51c8abd1ca607a46b4804106d60a342b8835717be0c6c15e8875064236d40828c5301d60ccc0ff8dc7142239d42b68de71afe194c22d86570cc206b43e880df016602d446c81610dd629f457f4161996e1c240b08cbf19c2285c14e41ad806238946f38dc708ca15b415e83211b6a28e40f4857103fe35fc329845b0cae19842628e350ece2af47298d6900820dac146835717be0c6c43a810518a603ac1998675142239d44e0889306e2137c3f2898711b202d418d8c5301d61d4c3ca8c6914ca27c467084170ace32dc2f684c882c32f7c07589f114ca31a42bf838102c1037e0188e251b8e15b42b8847301be33840d643719b8e15b4712847301be33840d640df8dd61e142b18a010e9e037c17043339b8e284473a856d1bce02c4460855b0a5e0e2448783531afe33841c181ac857b28e41b58a1106aa0314063885308fe11c20f4ca390cea1d9c4d684f903d210c43a184cf057a188c28b836b008e2c7c216839d04d2149c16b82d4857b119433a84c50a92225c484833283d313e44d6846514722af4287832110ea0cb419581e9141a26b433a8767141e02dc05888c10a9e156c4c1838913da243c48083ef0352188c49686dd096e0dc415e88050c0a17ec3a28a4887df156c2a788c1135a1a7c3b38549112e1a8c27285c3155a1c2c2bc41e983d226b434f86750ece28442a488970d46068427283ef10a610841708a0307bd143e27c850f073e0e7458f450f942211fc23844f9851a28e2262ca11109512d64a989550941105e3b386eb0f9e15ca1e1c7690de2197a182cdd51bae165446884c48063284c01841618f1213fa018c305096a00c451c828d02c212d451c87d900620dac0828354860b12d40188a110c8e28e419087430fb229fc0628326841308245054161886213e436e4131923a26744db89f88243116c32c40f1885a143a018ca13096a12bc2dc8a39141e00c448e8a33134e12d433a87670c5e1ce40e68a1113e60c1434f80f10f7e18a43b089031182153c0b089670e32048429487270262105c06383c28b7312d425784b514760c841b38a3906aa03140638547064d09462ca86d704a10bce4f58946819f033c51e42b185620bca2d3ca9d14262932260cafd0c06180220fca3d0642107a253c6730cd5002e00584c0866700cc35a40d58c3631c425382c901aa0cca28ec7bd0a39124e36d88d90925045e2bf80b7022d1616146863b060612e41b245838fce1a820a1c9c3028507c60f8882e8ae7224c5684293852613e2289c31300aa065a27cc045085a09a44c241078bee041a026c781009913ce6b98a1c8047008c010830e8037005c00d830e896b284451e44a7955e060a249c8c30379115e4318e75139511261b58349052906964db899d03490fbe27c88968787238c0628a7e870f035465f43838dd629f21c0c1cd0066125c50886e8852b0214562427780ae0d22121ca3318a61b6c121420f8aaa0a9a019c0330afd033e267846680672a7401980cf147200943b480630d3e284451e80e1041e0e043a1869d120602fc50984b50b8616e421881051612017c1c180c50dba29143c088e30ff60a5413b438394720dac1aa4381804a00cc06787690d3e29bc34e420f8ed2009401980e1019e23d440d855114662bc41e8890506861a74380820f0b8616e422a87cb070e0c5658488ae855b007431d4103949e16d2019ca9d0065039e638886e8067039c3ae80e714260ab40e78a3b0dea28f41908b09024e0e7c1ce80cf004a1da451c8383020628ec0e786f5147a049c51c81bb00650ab607380cf0e060f420b5c81f0629045e05c895c820728ec1908a4d06c60ce43fc890f15b202443ff86510986067c2dc82ac806728ec190826d085a0d8c14680290ff209ec1898033133e0b52073c0250ed215fc34e40cf819e284451e40cf8ed2033c37980250b0a1a72067ca9d019d036e65b8680819f033c06d40df8c821cc206dc57f004a1c3a067c57f019d035633c87dd13e1033e06a80cf01aa0cbc195832d1472037c51d8551142600943b483570ffe039c51d89f3123a28e43b480db14661a744d3862f0de2040c35240e79472284c1ab8bcb0c361da406f8a3b0aa21ffc6e385711afe284473a856d1b6a379c6b48e351c4a) (q (ReplayFast.packedGroup 6 0x15fc0788991147a0e5c33f847f006e1dac0ee8a770bfa280c51d832f146e15fc51a87890ed60774583849f083a28e4147839708fe270c50389971312264c5068a0f0f3e0b841a184d912520cb448085c703562a442a685eb09720a0c04387e90c2209bc42286a1093a04ec11782fd092a08ac0b383cf01260fec2018077012a18c40e3801904ae177452480a3000e095410a4037946a03c44c88a33138628dc2bf867f006e096c0f64037932228f40788397146601c41358a3514720a3c4e1818b18aa15c451b867f08fe073424d847108ea0cb447c83db038a284c4c98de704a228f411d8a03092a04f41478a35146e1e2423f837f006e05540fe8993079208d4348844284a338d4712899101e2371c51d856d1b6a2f2c30d8ca301860aa43628ce1142e15bc6558cb7197e12a4448864f08b6195c3308a3518ce2f7c1288d731082020443189450ce228dc3c4857f0eca126c5018a3d072e073449980ff0cfe24a41a289d909fe09fc28183e51ad107b609e8789147a11fc4358611039a126c0fc89a903d909fe71a8e250a8a0b9471a8e25179615144a88dbb1b96209c7148e390f52132472384491c8a0b644be897b04fe15aa172c9511c860b921bac4c10d4e14ba1a0c57d07990c9e1ba88f509f5080e359803481e303c451b415f9c6a37541a0856d0ef20fe2078c0f10b8228e4101815f0b82212a0afc5c1147a057c51d80f100d2280451a867f0f061d6c51a89c30cfe15f425d83e482bf03c42e08a3902be080e2bf8a350f0628f41908a1304062b645264203946a270c3c1867f147a11fc0e6844d10c229620afc0f1147601a42e0844d02be284c51a8a390b8228f423f80f10f0628ec226867f0eb61ccc031837f064e371c6da8bcb0c36328c06182a90d8a0e046b4828b0ae235fc329845b1c6a15b47298e251bce080c1bd415f946a270c3c1867f0c921754500886b0ac618f42bf8a0f0bce184425d84bf13b6057c39e8741141a29221bdc92708ad0c9e14684730a5e0bec17787d5110a24bc1bd420399462f2c154861b01861b146708a1681e328dc2e08a3d039a080c6e38327146a0f9c2be8ca317960aa4655861b01861b142f68381057e12a465b8cbf01e210ac327844d1386394c33f87890afe107c24c8765125e1e6c50985951bce0f946db845b0882338449d44419ae6195c42083251b761f8a1f2c57f146a1e240e688f507ca06fc2f5869b14661006110844087cb1e6c1f2831d05c1080e51b8ce114760f9c1938a131bce28d42bf87890eca17046e38ca317960aa4655861b01861b142f68381057e12a465b8cbf01e210ac3278db508b623d42b6844d1c6a394c712893b0a3635cc0df87b7040611cc22b43e7946e17041f38ca317960aa4655861b01861b142f68381057e12a465b8cbf064e03c4215864f1ad235c43db830d146a270c7298a390cfe1e242bf8765142628f40e68dc7089a38d4254841f09321004497879b0b29100651e85711c4a379c5268ad919c211cc49d84570a8a25440f843e799462f2c1548cab0c36030c36285ed07020afc2548cb7197e0c9c078842b0c9e35a46b887b7061a17042268e53147636d41018a370ada0f9c5098de687cf19641928dbb0f490c9e2e08a39064e0f9c51b4327864e28da1f3ca3d039a107c1bf844f073e1e04509845e864f0c9c29b84ed135a28d451d856d0b822f2c30d8ca301860aa43628381195617b415f8cb7197e394c51c876b14260f9c6f38dc719c235fc3b58db51476113471a8a3d039a12a423f8e251122193c22d8a930d5e115c7218e45080225f42ce800309ea15fc55b4537946e284c6f38ce10a3717046e38c67179631545918a33147615b46da8a35089a38d430d8ca301860aa43628381195617b415f8cb7197e12a47298e251122193c22d86570a36115c1928e431c8a36ec4bd840113b21cec3f1451b99462f2c1548cab196e32fc25488911b6a186c06186c50bda01b46bf4327946e170428d8a3b14260c9a28dc51b142628da28dc56d0b8211345e5861b1946030c15486c5195617b465b84a91ca6379c1938db51b8e2f2c30d80c305521b141c082bf1ad21ddc22d8657195632fc6708891071a0c946dd87a4889b113451e448998ce14dc51a40f197961222021c04301e10e4628d85b7072117065088a368b732f2c43d427f8a6609fa2ceca3b1b6a134c036845708e62a422bcc57113a515ce4d1819e8a7b01cc233448997be1fc4244437b947a2afc1978470806f08ec09e8297095a073423f814b056e164c01b837b09ea2a945234327947a1884190844f05320c9a29dc4a9153514de5198c530b161912279c4f31b750d361a18810811b08740464251895232dc6518bcb12760d3204ec59504a218ac04e41038b6a040c3eb81ac86470a5c13d408994760c8c04445298c1e12f2293c59508ad0aa630d82a8827f1d8c09f402f9c8618ec1d5802e882f218c4a28659104e198471486711c72393420b450f928a131672984c4860f1ee418344f98c5e269c40942e59c9636ec17284c884c309840cf44df89be060a272ce530a75132629a835b099100c6509803089bf1f7459043f99c4a372c209886307f225147148671104e0dc46eb828911a60ccc181884c882f0dc420b44c986660a22104c0eb0fba082222bc6570102198422b44c586e2392c20bc2890a76) (ReplayFast.packedGroup 6 0x59e48987a300ce0da40b386611b6e19942b683ce82cf27741af816707950fd615c83f48887379c5368a2a870f08241c3444194661eb44f4819e88570fc416a43819c8e0e021afcdc706bd086e308821a882f0a343058ad906da0d621e5c6610795104e332850e880719841f243cb8cca0f2a200c8b506e90fe631c83e487eb19c4262437586ea18e404088630572147c4ee8dcb104e28ac338837107ea0a221f3ca3518d20f9a1fac33309aa0dea1f7ca13146d0f9e0da88b48207328c08143e58cca0f3e04083cb86e2218c1d6c289128a0dec19942d180220054512400d801a0b421d1c61b09be0aa2073c2230636039a1d0ce4d09c90e06726853486b7392c1ad437b9c9613921bcce2b1c710dd66b987b686e3394c1b8436993a60fba1afc65507dd0d3622d83ee867f274c32b433793a61962192c6550cb10c364f8856684bf25446de409386d2024a123c25f1471040e1238102852b0dac14a422b848e08aa12bc80104ad0c165418a3c85ff184417f41ed940207b203bc0771479057e3b5815e853f27f4458416d888a05b2054c0a9053d026e010809a848f082412342fb86fe2932172c6b307410b5651d89f30da50ac62b98a3a8437086c0ca427586fe0a340388937088e01742528275056103b6076858882c721b40b140bb863a208c05d42c78f72213a0b1c33f02c6246a0a9c8f502a50a6651984e70dc50066146835f003109fe0368d7e84ef328c51a8bcb0c3631a426f8cab17be16e4115409d813a28ca12bc8890b45095614c8afa84a328cc3ba82508413082415442518cee216211aca11147908be5e58bdf0fe214e2044cc69146a1fc4044422b8a2a06d4030421b8c86122a10cca330c4a0f420c0ca3d13fa247c4f1887108c1058665b8bcb17be05840c041fd82c232fa0fac0db0f4507c615080da83db1bac39a86410f5d071e51a8bcb0c3631a426f85b90fe22f7c1238cbf19c222420c7ca3b0aa223d43b480e90686164428881c305e211543e587bb097a271c43384b2831728ec1ae89c70b41060665f88d682cf29ac20941638192032c1d1415f8d7a18ac3348ae482771f04423412798aa05846518103141104460fa812a81e30d3451d40998afe2b4204bc14f04ed02265e58bdf0b72215a03dc57f0ed613ba03bc4ad072e11c2003c0071096284451b4007800e28f45088a3680c3328c62981ad03d901563e3866e800f11fc51c85710fe238d46bf80071c4a2f2c30d8ca30146030c25781c700ee28dc670857f141a283c5098abd1bce394c044813d031607346e3856d00aa35a41fb8653095210c40e2806104760a34136836307fe077c4e740619b6a116c32b807117be08243628a17122618e40af84570f4a22440d68c550ed60182038c28d00ae2b22030c375002e161202ac007147212bc51b8089039a284c14681c700aa018411e878d0d1e00f416384cf09e229e2030c007095e01dc34f88f5146e02240e6813d0afe071c23f8061196e2b4430881a109c6033c0fc88ac80c328e42b88d7f1796186c65180c319c2015462a81830ade194c3628a17195628dc2bf8089000e12bc5078077141a073403084a90ada371c0da8a13051a2af47298de7038e38d47128071197e224454989d308ae18e44168db50fc61884150873a80ab02240038a39146e073409e847f038a01dc47a823b085a0a342bf876b0876236c55b85f70122087410d821f0f1a0c4c0c080550a2601ec135837906fa0fd41e54071947215c46bf8bcb0c36328c0618ce1030615bc32986c5142e32ac51b80690d3e15fc56886f70c220d04271868b18d211bc2e285b91042229c3f18d7315260c3403840899472001c2578a3714260a3403b8abd1ca62bbc5078a0d0afe33840e3847f0fe2328c5e58a3318a61dac27781cd1b8e15b4044857f14661dac27788f5152213b44d68af107a210ec46d810502fe26ec0a085f50be61f2c3dd84bd115a12cc0b187c713f60b84441876c811312a4044847306ea13040784089947215c46bf861b0186060c2b786530d8a285c6b4891313a60a346f38e351c4a04ec22b88910c7206b46da862117bd01e658482e080ef001c51c847f147609b451b85a706fa2aa41b1832101120cdc03b813d085a062c11d8079012e29cc01e83cb05aa063c04c81f080ef36dc51c85711afe2f2c30d8ca30186338400387f1095e28dc5098a3b0b4e0dfc5ef82090ade194c22d86c5142e0c846f38aef141e28346e381c708fe38d45198c530ed606b40e681ed0222049c0368e5300ee1e945788167020907c611a87e680ef38941f786611c6a01da0f6c4a91121071e5088a36838b0864552406191ea04f423f84c100c2156c32584010d3501de6dd807682bf38943308dbb02be0c920b3c76b09da15fc712816711e20c1422b83ad15fa16b20b3c76b0afe389421d8a970982149a03cca3b00f209b41b1808910a504ee6b48d7f14722a4c2bc87a51ae201c203dc1970fb628e4189819700f62312078c46f09720bec02486a0800f001c54e8a368147030c1c0409597ee2fd4299860d0a51024e1af87ef0aae2a92030c30308e6018411e8a9680870bec0214087865218e203bcdcb02be28fc20b40378ab610d2003c0f1000e00dc3c340719c6a38940f883ef08ae19840af4037942228da003c991089a001a00cc37906a5001e51a8a370f12))) (q (ReplayFast.packedGroup 6 0x164441d80e90dce0f5c28880d90aaa04c45068a810f8d027e48e8a35007a270c0e687cb12d214f201ec5870d0e28d44e187890a0621e427f4001946e15fc51b8001035200f451c828d14762844257809f10ea0d3c1ce847f08e1027e51b8a39007a00042578769013e0354519861f051a28ec2a8810706560e7412e893713ca139c2984107946e28e401e80010ed21bc434e8a3b03520dfc146859307e216442e440d583520dfc50880571216032453c409f946e000451a86f10ed21a1432f4001946e2a74000407180ba092c1bf828d0862015c2c9819307e2027c0838590800328dc2bf8a39007a063c00080d5146a01c45198a3714760a343e8831d06fe1da409188c1037e0c2c2f5828307e2177c3a68a0301de03841084123946e28ec5088a39051a00f40c780011b8e15b46da8bcb0c360494670869f1ad20fdc06a8c6907461c2450b8777158e28d40388a330cea314c18e837f0ae215446f38769024638940d18661016a07d415284731afe0fc448980c9019618e442981d701020c7c43182f683e30b1c51d41a39c4a28ec2b68db51796186c09283f707461c2450b8777158e2c8c51b8a111bce2b0c06d838d0102218c17182c908e610841b8828906660eb41bd4123946624ac4f98311134e18bc18340d581aa1c1c51b867f0ed2197a06aca3b063a063c06a812303e2230401e8a3906fe0a340d142a5947622f43da41f183e21c1c51b867f0ed2197a0f8ca39007a00040388a371476284414685510ed207d40f8884b00661c0c51987ad0cfe28ec2de85230aee01240cf842f134226ac12b863f0f1621f20f8ca370ed219fc32f4071886201c20c7ca3b146e2702092ccb709520f02091ca3b031e035418e81f1024a1c1c51d88c114720a3401e800112560dfc2a887f7093a164c137812308ba0e62092c1f101aa28ec0c78a391b8e0c742b887071c4a379c51d869f1ad233845e5861b0552047c3848a170eee15b46da8ac70cc2319c51b867f138628440fa86cb0f12049462a8b2301b60e3404088630742209c6e589dd0f4635fa0faca3b117a1f120f8ca370cfe1da432f41a3947624ac000831d0aa21fdc24e859304de048c22e8398831f28dc51d89c081ab28ec18e8a39007a0dfc1468551146e063c51d89f3063a21a401e8a39051a154451b80d503461ee442783bd118224dc53a83ca834728ec4f9831d10d228444818195034614b40fa83ca81ab28dc06a418f83c210ac41140d5947628d415d831d0cfe24742a88769141e15fc3c489c1141a0f943dc87ff109e0f3c198403d946e2a7401e40af996e115201ecce11796186c5ef87f104121c2450b811f146e28ec2a4857f141e28e42b88a110ada36d46f383fd05aa389401e80af0c3e1bc41528a0d18d2063c6b4877708920e3409086611afe1e8c4ee8a3f10c608944138dc71b9500f66e38ce11796186c5ef87f104121c2450b811f146e28ec2a483cd1ad21ddc0ca831d05aa38941fe8a390ae212ec65b8a110ada36d46f38ac70cc235fc48986390102218c11288271b9627743d180d517962f7c3f88209146e15fc5088ce10ed219fc3c4865f039a1d9401e884b082500f60f8842d051a28ec2a883430506280c067803d0e0e095a0f8ca3318a6162c0f840d598d2035222aca3318aa06d429f4449996e03521c3c84b1c690b561fe8a390ae233845e5861b17be1fc41048709142e28dc65b8a3b142215b46da84d50c8e35a416a82bb18d212a42dc8dc7070e22446bf838d08910b5651d89f307fa28e451b8549097615fc507855119c21da418e819505aa1ee447b884f118211542bf8a3b0aa21e243b283e488ab371c2278a33134e18bc3588946889f31a42dc85711b6a2f2c30d8bdf0fe208243848a170c8e35a46bf89130c72135451b8a3b142215b40da80db089311e45e5861b17be1fc41048709142e047c6b487770242379c04088630572372c41382c306e20a24199837b1456212c71a43fd947215c46708bcb0c362f7c3f882090e12285c08f8a371476152425d857f142215b42a88db51bce1da451a8c670cfe1e2432f85b90eca1bc4481831d079a371c6b48777158e0f9471286611afe244c31c808110c608944138dcb13ba1e8c06d858b18aa05821f2ca3b13e619ec3dc8987109e076c42a8342812b2f2c1d1808101290b2651b8a3b00f50256431809483eb015c53c40959c4a2f2c1128945104e12ac6e5837105120ccc1bd8e450a5e025400e801b059207d21d6c945089a38d217bc421092e0dc471a83ac85ab15fc51d85510ed227cc16a82f7028d0f5e51d89f30a390c5e4e1891d062d01e64e386c9099e01e21eac5bf0b9621e41ea40ed81da0ff42ff431787ae22a427f43058ac628044a088af1632130c19c402b88fa0f940158317162a0c121f2c9490d261eca01bc5ef006d0f1e71a83e483eb07d44ee43b992760dd2142c3b9078e0a12192c56d064904060808824868f28ec1a383430a150fce3d1808110c608944a288270956372c1b889dd0512006c199852f06f50d964ee8081044f372c4318827044b38941d0418586ca089c0c28224828f051c4b843a1894e12ac1b8828906660dec1d083f31c6a1e5a222c5cf088909e62958acb04f1104e71a80b3016e2c442398e25082511162e68388879f1b3416b4393839a0c841df8392879728cc4d3866d1171) (q (ReplayFast.packedGroup 6 0x1c2408f8a1700563894136847d005e28dc0328001064228e4331890f146e0bec02a802b06c601e420f839500661b8471a828d008611f41368e2519c22f2c30d8bdf0fe208243848a17023e283c6e3857f0ae2379c3b489c31afe28c46348449152602bc08b85f909d2027c34a833708050196577800106c60c8403c841f125e11f451b857f0ed2019405280711335019651b80550056000451c836306420d5417d8079083e0e540198e35073a24bc218842d1c4a33845e5861b17be1fc41048709142e047c5078dc70cc6243c2bf828d0ae232dc6f387691ad209540c2868902de25243bb81d7009217bc2fa85f11afe2c2404a883b08e6059c47b8881038e0404364811c805f28cc629854703fa107c2da83950c9e00cc370802f15e213a438685e90ff20ce43e588cd038602441f48817101e23ec2bd402f800228dc2a3841f072a38d423e8dc706420a342b88de71ad202fc13683631c86391401783ab12f625f449a8064817f059c6bf40af8002379c51b87691ad205bc0b385ef145902963b4815302d501e65088a368057000451c828d146e284405f8001064228e4331890f146e0bec02a8de70afe0d8c1aa8dc700f2284420f839500661b8471a843108fa09b46bf8ce11796186c5ef87f104121c2450b89c318d2112454989b7023e28c448e8a0f0ae21da4506897f074a0cfc01581170d1613a42aa80a51b6e1fe41ba8091015e0fa4517862f102e0bca015c41f073a10b4136828d06420d8c12a816f139e00ac0eb85ef0bea17c40be87c705fa27cc513835d16121d1a05fca330cea225405ac36304da217420f40a78cf62702052c91d13e6152431383cc813f2f2c30d87f104121c2450b8a930c72019c6db851f0b5202ba04ac42d04da0d8c3b4868902de00ac02485bb1076222c440838480f328dc0008a390afe015419083630ed22834218807900e227da03cc57f1422107c1ce8395085a09b448e8a0f06c60c841aa828d0ed20954344816f139e00ac0eb80490bde17d42f8817d05fa27cc5138b09107605dc4458113022a07640d288dc80e32024403883b107e16aa02ac055146a28cc51b867f138600041908769147215fc3c4865f039a029458382790cc62b640cf847d07262c24430870701f9015651b80011472015454e82fa80ab28e41468a37146a19fc4e1800106421da450783bf0afe1e2432f81cd153a2834331890f15b209b423e8393085a2c242338861031a1f2c07e807302ca1c144b7805480030004251403d802603244854001946e2a7451c803d06fe28dc000858703420a3451d876900e20db41f8893701e603bc197832b069205440eb8079012a29d40a680331466082c27081e9140611bc2f782e1130e109a04ac7690b0e01e43438a35138621e433e81550902085450183d50f3e0b8456b874d0c9501c62c3828d0aa21da4053859101d20bc451985c90b7e172c0708a0d012a29d40388b09073a09a452a40958b9616fc2e285c9141e1a1c51a83310632270c16b851107aa1f2c43a831480f31374228403d9796186c0928ce1146e28ec0008a8b1ad20fdc51c8571196e28442b68db51bce2f7c3f882090e12285c3bb809f1c4a371c5638661016a027c7128de71796186c0928ce1146e28ec0008a8b1ad20fdc5ef87f104121c2450b87770ada36d451c809506da371c5638661051a23dc01e8a0f0b0e06842b88cb7142206146bf89130c7202044318225104e372c4ee87a3038e073412784c100f1025601e8a3b013e38945e5861b024a338451b8001151635a41fb8bdf0fe208243848a170eee161c0d08a110ada15446da8de70ed2029c07486e71466315423981b50542036c1c681210cc2073403ccde7019e371c24b83c6807b28ec03c8875146e00045078587142228d401e89c3049e07343e58a0d0bea17cc23384bd00e624bc53b4079813e38945e5861b024a338451b8a3b00022a2c6b483f717be1fc41048709142e1ddc51c8571196e28442b68db51bce371c5638661016a027c7128de71796186c0928ce1146e28ec0008a8b1ad20fdc5ef87f104121c2450b87770ada36d451c807906da371c5638661012a161c34381a1051a15c465b8a110ed2133c0c28359121e35fc48986390102218c11288271b9627743d181c7039a1e24127850302c200dc40c8b090b3e07ec62a8825130e0af205acc5303fa35fc2da838d0f460d9203cc095013e38945e5861b024a338451b8a3b00022a2c6b483f717be1fc41048709142e1ddc2c38687034228e42b88a110ada15446da8de7014e20ec5198c55017e06d415080db071a048433080b5147616442fa855105e21da437380e9141e1e240e68a0d00f2062c3648146816b31a4057818913ba28fc4318225104e371c6e54095813e38945e5861b024a338451b8a3b00022a2c6b483f717be1fc41048709142e1ddc5078587196e28442b68db51bce28d4633803d1386093c28180bd016a02e433e8631141a17d41708dc713f6223456383fb0d9e198462a8157071a35fc04a409f946e283c51d80010b0e068451c828d1422338448e8251020e21d4580809f01aa0db447b83591b8e243c2278789039a146401b85e5019e125c07b41078002094451d89f3123a28dc2c381a1147228446708869007a371c227824f039a144406784971621035651d89f3146e283c2c385510ed2) (ReplayFast.packedGroup 6 0x30c5ef87f104121b140518a3b1b6a15b4034807b147215c46bf8ce1142e23945188dc7158e11fc038809d013e0cbc1968adb05c2016403d802f0002001c03480710a86284450082e10c82212c53c808d12b50166561840d00b1027e5088001000e0a145e5861b0002328c0618bdf0fe208243628a17014623940178007146215b45638d7f147215c403d8a131bce28442bf87850ed6135420b846715c6155404f857f005e1e145008001000e24745588316813f09dc036808110c60ae4332837105120ccc1bd8a2b104e372c4ee87a31ad207e455b409d8afe1dac0d58a910bde153425c83130f6102360d0848e80e31e1433a8a01123a28d450387330686140c141821a80c31f2c3e888c702fd0166629806118d21002021c0430d7628da021c4af1796186c0008ca301862f7c3f882090d8a028c62a81ad054228cc0328071146e14ec15f8a31147235fc1b1800719c2049c02c83e71b8e02246db80431426379a021ca930ae2147c033835f06ea010c126408980f215fc01787850642000411d83630906158c5008007123a0fbc1ac890f06fa178402f81cd08da07ac4528a5e80b3073402c4079946a073425780598642120c236832106c600bc2b18a010002001c48e8143162214442c0835904f6243c0f0805880e3284451b406580ca21fc51b4065947615b46da8bcb0fe22f7c0008ca318aa06b4519861b0186082436280a3000e12bc6e38a391afe15c40328a371426379c0388a131bce28ec017806900ca28e42b88d7f095e15b46da8bcb0fe22f7c0008ca318aa06b41508a010c36030c10486c5000e247426a80a31386192429d82bf14622b1c670812704fe020443182b90cca0dc4144833306f628ac4138dcb13ba1e8c6b4869f0afa0bfc42588e080e32824510877b057e28c4563837519c20f9a032ca11146d01660178001000e24744e186490f26206409d405590c628ac1fa401d803a1cea017c02f142628da017c02f147a284451b402f80aa12bc01782fb147100be25780550642000424181cd00f20d8c6f3802f09522f2c30d8ca30186149465b80a3000e2f7c3f882090e522a6c15f80890e2e10645448dc71c6a28e46bf8a310ae20a340388ce106aa0bb454981e1146e19d43b58a0f141a09b414280b50b5a02342f885ef013e019411d805880cb314c032809d045e36dc19f83b8813f0ecc169894905fa08c41894089942228da03cca3700f2284451e4079805e00045198a37000e28e411d80550642120c0e6828d00f22a7438b841905da01662488495035e0734216813d075e071452381df00b101e65088a3680ab015400080071476060451b4055946e284c02a8001000e28dc51c802f00f2017451d88f5123a0dfc146869f011201e451b8a3906fe284454e809e811328cc10c8af10cea1dac276882306222ad40868521144e112c55d4079946e284c6f38bcb0c36000465180c30a4a028c2548cb717be1fc4104872915360afc02a8007146e28c46da8d7f147228ec038806d0ae223d448e84d519c2284454e8079037e01ec6e3856d069a020404a88271b96277428f893b0112270c2d7815f113101e651b8a9d142200040038a39147633846f38bcb0c36328c0618525014612a465b8bdf0fe208243948a9b057e28c46bf8071152636d4036857109aa3154117893b0a3e0c944ee856d147e02544138dc71b95019600080070afe073447a891d1466086457883d10cea1dac27681bf00f610ec0cf8141156a15542f985f50a4224245078a0d136e14143e3898b02b227ec23f81d904422ada02ac055142628da02ac001000e28ec02a8181146d015651b8a9d00aa019451c807900020dfc2548cb719462f2c04f8c5303061ca4670889080f300040328d691472371c2b88bcb0c36328c061852501460a2c03c8777147615b46f38db5000e13541c68121010202544138dcb13ba1e8c6bf409f805e015c01e8a78812b379c43182b9006501e66708a1680ab019451b8d69153a36d45e5861b0002328c061852501460a2c2548cb70fe22f7c104872915361ddc51d856d147201c41c681210ae2379c00384d51b8e35fc04087a310c6277402a407199462f2c3f88bdf04121ca42548ce1112101566e582b900a901965088a3680b310dc22c402f8002001c48e8a351472270c51b867f1426284454e8a3d039a00bc1f183ff0afe0bec0328a4c805f00040038a37146a270c01789f7100e202433f891d147601e451b8001000e00bc51a8a11138627dc4048803100e28ec03887f30fea016203cca3304321dac263852080b328d44e1857f0f12016423784c714d101c651a8001000e24742bf87890b621d94513884b162100be51b802f142228f2017ca37142600040e6802f146a28dc33f89c31472001c48e832114222a741f1857f05f60ffc33180659406243c4548789006e063202ac82700670b0c1b8828906660dec515884b1c6900be51b8a13146e2a746f38a3b0ada00046da84a91796186c65180c30a4a32dc15487291536028c15f8d690eee28dc51c8571000e1354508884b1c6a371c5638ce1112209fc040886305c619941b8828906660dec22189dd0f4635fa015c0b115d900060008a13146d000651b8001142228f2000c4a3146e2a7402a8cb700020c841b18ce1146e1da45e5861b14720bec331857f17be243c3f88a0f0412)))) (q (q (ReplayFast.packedGroup 6 0x14245434057946e00c46338c53042e28d4519858b16421d8c2cd89c3147219fc05781ff1ad233845098a111bce0d5c197832117be371c51d8db50f1209e42a4807914ca15b41a1830d142e1ddc56380e100ae0e3404088630572036451d8ae7132e28dc0188a351466270c33f82790f1201e41a1859b053e0a0c26c89c081b3010429780ef147628cc44a891d030e27cc27c80d90a9e07c40ca40ef9c4a10841b880b506660dec4a2884b1c6903863c486eb0c922b6c2ae40dd86b602fe1c080be81ab0b7c6e38dca815f28dc057836b14722b9c5088355147a031406380d5146e28e4057836b15ce0d540f080c7018a28440188a350f121d9c0708a6081ab28cc14988531581033e5098a36817f0ccc05acae7051102be5098a36814b28d405088868147147c2b889dc813f0dac022828d0ee102765008a350c7a158c376831d0e9e233a038ce250c9e2b1c0384097924a2f7a046c31d087d02262fd826080f728cc629824480f328d436088e880af32dc02b85b480b3314c02c40718cc2389403683f280cb28cc27586c10e6e019202cca6500b1019651984eb0b2d018651a866d138609e202fce25065211cc1fc40578446319c51a8a3318a6162c53289d480ab15b451f403d947614443f4803c80871434170403d8686095a019ca350b16319c3f88d7f1796154c12385a9194500be51a8649000228e4147896d13b500a60738762800300041468a388003000443f8a36800300045098a36800328dc54e8029146e00bc2b18a0114720004190836303762934487843900c214443e588af119a0ce2000ca37153a28e451d803306fe010c02e8a37005e01a402f86750002001c2a180791ad235fc2b68a111b6a15c46f3802909aa2f2c30d8ca30186028c6e380651c6a01c463483a30d8a0a2c3298ac7007a186c65180c307461b146708a16807b244c31c808100aa209c6e589dd0f4633845e583a315ee328c02c8b2318a6015c01e8a7880f30004003891d0a4224242258abb0a0901c6507808c80cb0004003805f134e28dc51d802f0cea1dac50080331472010c02e8a1106fe00a40dd844700f20ba40b6814907ba03d40d983e107da0be417e8281065e04a4513880d06220a6439c81a703c20504124835302d208b43f7405f946e2a7402180331466015c51b8a1114720dfc01e8a78808700bc51d8029037628d44e18a370cfe1e0c51c864900660f24000800706fe24740218029006628ec0dd8a35138600bc51b867f0f061d5c5008a390c920dfc18081cd0f3e2a740b140438dde05dc442886b0faa0bbc17e83010c7a283c30386110ede0262019cdb5147600a40dd802f0002001c51b8a110afe1e1402f8a0100d2371c01986750ed6150c03d83eb03ba0d0c141819509c211bc2888adb10ea11fc5718ce11c6a027a019c02f005206ec51c8a3b146e01846e3856d00be00040038a111afe2f2c30d8ca301861fc45ef82090d8a36d42b88af709aa28cc62a8065054206b46708e35045614ec2b7803300520524223802f0f0a15fc02185590bd6018c09c83e108d100ce3278c69158e00ca030c90f087229744a0405f805e28dc3c28a3b0002001c51a89c30cfe1d5c0348071005228e45ef8a3b1afe28dc51a8c670b7200bc3c2867f13861d5c5e5861b0002328c06187f104121b140518af7113614ec15f8a310376134c0038a111b6a15c426a8c55143601b40908dc719c200ca014ca37142600a202cc89b0b6900a60148059147a017c3108a9d146d017e000800700be269c014802f147628e41bf808900ba28dc33a876b0a8601a404b806108962634175867b05fa0c4c411819503560c442708427144d018651d8a390002001c48e805f134e00bc51b85430cea01a404b806100be00a451c8089146e19d451d8097141e28343b5805d06fe111c13983dd036606ac17e857f005e28040008007123a1ac41888a7112c5018603d8061013a1cb204bc02914720dfc0448059147a12bc01e805714f1023601780690002001c50685430ed619d4500891d0c9221ac17388230436135c55540899476017c51a89c30002001c48e85af0cda00bc5008a370a8601a43c1875b0e66037410d831d0fa22afc107405f8052016451e805f146e2a74310405f9466016451e802914720dfc02f8057095e00f453c4079812e053c13a405f805228e41bf802f0002001c48e8a351386192451b87830cfe0f2402f8a3b147200a4000802f146a28dc33f87830eb6270c32483c900d20dfc5008007123a0f7417e83130356289c2aa8599054e1f440ca825a80bf221452c87d50356134202cca11146d00a60148e35146e284442540338c36328c06182090d8a285c6f38033116a147a019c06d0102218c15c89dd1b96209c2578032808700bc3c285630afe179c5078a010002001c48e867f0eca155415387d50f9611a40cf80630bc21b24391877f113e262c46e873f03b100a601486bb146d00a6021802f0ac60004003891d146e19d43b587850afe284450981dd07d601641b1832100f22a241ac890f14720eec2f08a5f089600a451b802f00861dac3c2857f0cea00040038a1307d6016404c86f9142228e4190836306b2243c2a189a70ac62804044806100bd00a601483050626081a02cc02f146e1e14021876b0afe19d4000800714260fac6f381dd142228045e5861b1946) (q (ReplayFast.packedGroup 6 0x28da003c89d089a28dc5088a37008a00f4190802f004a28e40198a35000e20340248001029628ec1958297065a0ea456a804b087a108c47c8433026601cc001837f028a11dc012823b08fe09ac0e280930722065a017c025000e24740228a35162228dc33f89c3007a0c8451d832b065e28e4019837f00020a5c670802f142628da017c035140201a4442864910d6050c3c188b715ea20f43ea82b1039a0f24447854d07e20bbc0178409080a103c02581e10b260acc09781a9025606540378a0f008500d66f38025000e247451a8b11064228ec1a189c30ada36d45e5861b1946030c15486c5142e15bc5188dc7158e0cb4195832f147235fc71a8001052e135465b84a9039a1ca4448806d0102218c15c866500ee24ec244803500922b540a5804b02aa09bc24e848d06022c343cf40779bce0094003891d162228ec2b68db51afe38d426a80010146372c221882701ba0de416c829f0ad622a42a988f5056101ce00081d304062812019cce1008a28d451b80a70afe1e2401980730cfe284c03b4073839a01ca03bc025000e135471a8bcb0c36328c06182a90d8a285c3f88a3517be319c2dc81031afe0c846da806d0ade28c451d856d0242371c0408de710c60ae43328a39123a0734588800111f20cbc2b8829700ee02e42f582b1044223d46b487a313ba372c221882701ba0de416c8397161607bc2b5826b1352154c4ec871b0e7501de0128a35000e24745888001053e2bd2019cce11796186c0128ca30186011415486c5142e35fc3f88a3517be319c2dc8103152628dc2bf856f146228e471a800709aa00045198c530ed6162c58e837300f6147c03b8321147636d46e3856d064a028c0408dcb01aa0ae43328a13132e379c26c867b104e18445158cb701ba12a41bc803302b501de51b8a330ed6011451a87890afe19a40ee807380020e5c53b4049800223e41624045946e000455e8a3880870094003876b09c2283426b85b2807b000401bc47f00ed00960128a38806b000425683a7075200d2015c9450089009651b857f142600044cc80430a9606ac05880b70092108c57380a5051e009451d802b146a00dc1cb803d065e0cac47c803516160754096813504d60d1c1938196807b0294000839714222b9c23f8470806f28ec01e8a850df617aa015c00100920edc05240259426010c57380a500022be45268037121e2b6451a8025005500f63b4854b078628ec05c80b1016e17bc01e824f063900de000857f15f229344878036808728dc052808d008600044cc898f147615441478769015e28d4053837f00e607843ac83f101d901ce0528049011a010c03980af146a029c1bf8769000226644c78a3b0aa22b9c14780e90ffe0db41f889370192032c19581d7056e05542eb80f9153102be0528049076e0002039ca13146d010e000899300922b9c052828f072e1c5451a8a37142201cc02180bf06560cb417280ae817f000423f80768087023451d834300020a3c5738049014a0e5c05f832f11f22c2c137849d039a010a05fc001014a28dc508847f00ed01ce000828f15ce023451d8049014a0e5c38a8a3714221da451a898f132e264c2a8864713e60aec33d882300e6113458840738aaa28ec0008423051e067c51387cb10d20bf4039832f0d860b3a057c00113860d1407f403580020a3c1a78ac911f200d2053c57f0a81023651b8001142206f2024cae700920234024800115ce02940538a13146d029e57c8323149a07844878ad9006e00ac51a8025146d02360578a33146e000455e857f146a10740534049800226644cb8993131202340008999131228cc3ba80a5036e12dc13380491055023651d8a330eea02fc51a806113722a1426c8a37033e1bc40468902817f000455e8a36815f284c51b40a7946e19a451d85510eea029432f85eb0df602e405880b7147600041478789007a0cbc20b40a5856a28f2015c0b7005501ee28f807a813b01b46bf407b8ae2019a038c571067d015e633807b146901161ad8797017d00a651b823500ae011451b8031146a270c51c85710cfe02bc0ff8d69019e379c1ab836b051a2acc197832117be28ec6da8789005228dc05780cf064228ec51c8031146a1e24195832d065e2acc146836b00ae01144e18423055e0b3413780d9018e1b740eb81a91326265c41989c1014a055415b4029885a010435081e7142a0bf4137802914720a342168a1504de0dac02286a105fa28dc0188a350f1228ec4e1867f057624744f98071146e15fa038c071146a1e2451d824f10f225640774071814e261c07981db128e18b40774029805228dc2bf402981e614bc01486f1125a187c0b8869d06861c4c38885a2805338942b68a371422319c01482231b8e28d467080711c4a15b451b8a111b8e28d433f8c6719c21d9c547813f142e1ddc56386611afe244c31c808110c610841b880b506660dec1c3894480e331545328d7f0ca62b1c3308071013a1dcc0f680db061a1e8c50b89dd071a0154113409d8fa238942b68dc706860384141813f142e244c31c808110c60894210882706e2372c05a89dd06661e8c1bd80db128a27644a584b280e315b45088a350f12371c4e1867f18ce270404e80a510f204fc1a18a17096a244c71a805f00e206ac06f40f3946a13f44ac872281df072c51340d9851a0d4c16e82db02e6) (ReplayFast.packedGroup 6 0x379c1118cb719461ca42548c67027e2a6c08d8a930002073412c8db5010e023c2b68dc70102002c15f864f08fe006c03a8863057208e40f7822102ba38d4573801d01ea1cec2f58410803b00040e682591b6a0574651811b011e389407780d5012618ec00e84f2809b0ab439d40199946277412f8db50032154a021ca13146d00ee51b8a3900022b9c50989248033096402b893a8013008c23f8a37001e0004011802f07b22b9c0e68a13001203e41b58a3900820a340198425002e031c01d805b0ffa066c0cc82f506260144243823703bd005e146836b002603e40e6885301be02bc1a48495004208a422986a10032034c066883680130004011802f15ce002401880dd0e8628e2004c02315ce284c0008077073e0e74004810105290026573800f0002008c0178043146628e45098077127a0a6c1ce839f0dba0d846518c53042e030c2928cb709520e0c6708a17057e28c46bf81cd008a36d4047856d1b8e283450780ed1c6a005c50189fb16120cb4026819b033206440ce820d04260c242b28221043e012c0448023073a00041cf86dd125e000c04783af07662c440e083430712243c43b80091369022671280831c8639144b9879112fa25ec044817a802f008c03b839d142600041cf86dd125e023c573800f005e07342b680451b6a371c6518c53042e030c2928cb709520e0c6708a17057e0f640218a31147235fc00b800301da38d404b808f00020c0c0248798812f020c712809716221e8203bc08f15ce008c007802f039a284c2b680451b6a371c6518c53042e030c2928cb709520e0c6708a17057e00041ec8043146228e46bf8017000603b471a80af1266280c04d87d5012e020c18180770f31026e007802f15ce008c0578a03039a023c499856d1b8e03b471a8ca3138612844608343060618fc41a8082812f023c712891d16221e7c03bc90f14cd011600080971471010e0218023005e28e403b8a33000a023c33f8001039a1dac022409781b229fc1cf836e8107338410b80c30a4a285c6f38001158e198405a894510c60204036811b012e03aa03fc1cd0c7236d406c8321073e0e7414a4043804600bc0e6867f0002121c3c784f5047a094c148403386d60104017847f07b207340f38033059613d411b823f160a008402184950922077c07984db0ffa09a403f404388fe0734058809b10a60ed4424403383ce010407240238e5628da007c00f10fe28da007ca37142628dc3c1867f001e28e432489c3011e00041ab836b051a2b9c2b180830046158c500800106d61e0c33f89c3011e04140038aff00861f44019819505fe184408c8a7a80470d64205835100461f443e5819505fe184453d810b03c2043c21a40838ac61e0c2c785030a320a1c003840a8047243c4a0400f801e023c43980ad015628dc37c858d15b60432007c02f08fe15840478873140219240008a370f061be439881cd04422c1409e8a330b1a003c041401b8046006c3c740d58002023c2b68dc704b236d45638661016a251443186af010100f6047856d1b8e1abc01e8081012603540524075867e0da42b68074823732dc346408f82361cac51b40739476023c241832106ce01ca088c13702220082072c1cd0c1102fe519823902660392007c23d16390036256807b001a12b403d83210906003c05f4121946e2af451c407780f600bc03b40a5814a0e82037c06f10b5047e3148024802b118c012401380260054196829481f30ddc07c407180e228e204cc099146d02ce13c8a34809f02f451986db016e02cc6298217009d01960328024823b0cac168411b88ca01ea08ac9830049044e4d78024820f098c01240a98152009203dc07b000104161978240807f15bc5184007800e0cac0824007800e0c8435d8a36800f0414083834b007e046c080834b000e28ec56d8a370dba06a4063810703c200fc34f8115005e044a08dc0070dba031c0128853026e11fc26681f9014d045e429813708fe13340fc80a6822b28d40868649138619f4308411390a604dc23f84cd03f2029a086c785146a12fc32489c30cfe096c2ea875b032a046c1cd40f9885208fc23d40f381a608dc11f8582816b1994079837b01f202d2083c34b020e0cac00381d10db9041e35d8a36820b1cac51b410383a20d22080c32f048103fe500838a81fb31a451a802f090900a66348a35005e328c13e40258052009207cc0a5066503de5088a3c805702940154037814a00da02fc0a500bd03d6052837481e702941b84095814a0252077c0a5044903b6052844c81d302940de40e1814a29da06fc0a514c103760528a7881b7029442540d9814a1c5a067c0a511d5032e05284708193029424d40bf814a2192058c0a508d502be05283de814f17f4052ca11146d01de3a18239039a11fc24380310862133c429807680ff0d2403f81928147156c46085068127371c2b689d680e701cc19a400f801e00441558b26811b224c4558194810708cc2ba404f9642110463440218392294a00fc017003e0084027407b895a001a03bc1930f020992039c083036101a6484806880df0cbc436835480d31c9435b404b917624041c4404986d6010a022c045052217ac1108252808b28cc3d681048087288c43b403d93ba0ca201ac5550f5a067c31f83d280671e4c324810b116d00be0178024806311fc160402f8062))) (q (ReplayFast.packedGroup 6 0x28dc33f833d0996055400781750691004e51a8a370f120e5c256867f054601ec190832d065623e41a48a3b07b61b740d087cd0a92112c031838f0799003e0ea87aa800b00dc03d8a390242004c1a480bf054628d451b8073000a270c0dc8a91001d004e03d8073024228d451b8a39159a0d5c3c484ad06d60a8c0d080c710ee004c03e88f90f9a018c34f81e30119004e0908a3300c212b403d8a39024228cc51a8a370cd20a8c1b580c710ee04040398789000a004658389c8801f10740f3400180020a3451c40018022003c5198001039e004a000c01f002200041b5800f14662b9c01081050ac6012407f802303421844009402381ee0004005836b004a004400f8ae700420cb408b83488043284c1a8401f80221e14000800f146619d40f080c7018a001c00e80df0ed60faa00ec00101ee031c003808f140a2c0c54e811d003a145a008c0f70016002451a800f146619d4000876b010a0044217803314710046012821d08fe000404281cd04a62c14008823f046e0dac02386a1003e0ec405881df1471007e0008009010a28d40198a38803b1f54487894080271dac04c400f80161cac23f8001004a022c0074011839a007a005c08f0d3e002451a80011016002c2af8009146a00bc39581cd011e002c4398ce1141a283c5098ae70142328c6348001003a184407d8a390096004451c872b001228d457380010036002c3958ce1014200743088009146a00bc6518c69000200840608bdf01ce046c6bf8dc7011e15b407e80290a4a285c4728a31152601c426a8873009628e40e68a13141e2b9c0228bdf18d2314c5328029146a00bc2928a171946039c08d8a93196e12a4047856d1b8e379c6da86af0102025404984f312761cec1218c7b18fa1b7c46c86e5131603c2008ce2501da006c0228e3518a636d410b8d7f0022046c0098b210356236436d88f50e3d00466f3808f0ada371c00480fd005228d40178525142e23943278ac70cc2328c634800100da02044318945014a02d4049879109e61b7c008873a8043002c3958ce1001203f40148a35005e028400e86110a4a285c4728a311afe135451c8cb701f61d443ae8755039a023c439856d1b8e26b45098de715de28345078ae71946000453f8db5158e0084045821d0aea08e4011804f137623d4280402382362a4c3578081012a024c011824b06fe0174084402195ce1cac5098001147229fc6da8d7f001633840048029146a00bc050801d0c22149450b808f0ada371c6518c6900420204036811b0036004a010c009146a002c573872b1426023c00e8a391bce15b467080fd005200bc05086110a4a285c4728a311b8e000453f8db5158e135404a80930eba1d546518c690042046c00d80128043000453f8db5196e0084011cbdf19c2002451a802f095213cc49d8ca318d2023c000804910be1f241a1801b048500861ab8000803b023c00580a1015602ea00cc56d04e1004e629821714662c8400c401194ca0d5c5ef400f827a08e40f2883080172b9c102800f1426000451c89250015003e3958a130002004c3958009146a073450980451b6a00a4000892d08fe008c29280fd19c2285c15f800f146228e400d8d7f035200740638011020a008401883d0802306a40e6801d00220a540004031801228d401780010036314c0768e3508fe0734047856d1b8e328c30e862504a60d0c712821d01060c0c2ad80490711008e01787e10f0a228453d822104a50086047856d1b8e002451a802f194633840148c69000228e400d8c53042e2364590803f158e1b1450b83291afe03b471a8de7023601b4549808110c60ae41ab8bdf14ca1cec28f80f51c4a00f200ec34901bd006e01780310e860372007c009146a00bc0008a33006203743a18a388017002451a800b10160002005c72b1426023c1e681a10002002c047800f0799002e0e680451b6a006c3958009146a00bc0768e35000211fc1ec8dc71afe328c5098ce1005231a45ef80e70ade1b1450b8a3102362a4c047856d00e228e40d08de7065a0d2426788530042314c005821d14ca0c3c07a80190e75006e00980de80332a44249400f8e56284c51c81a10002003c1cf839d06921b741b58354801f1cac0078009146a00bc23f80010692040c09b8201014d003e0e680e0801738946f38009146a00bc6518ce1005231a4073856f0d8a285c518808f0ada371c563866108fe35fc000811b01da032c2678a931c6a0d24629802114ca087401e8083009a147a004c009146e009404785490682002451b867f0de22a12004c0230002073423f83d900360024519815d013e28e2004c0090076270c0118043146e19fc059808f0f1201e42698ca317be088c0078ce1023612a4633813f196e1ca454d801b1ad213dc00582bf0c9e036c71a8de7039a000451c8d7f008215c43d1852f00ce0c9400c805510c60ae422180b480370024633800f00762f7c111813f001612a465b8ca30e522a6c15f80230086338408d864f146e1e2433f80db1c6a379c000847f07b207344e1808f1b8e006c2b68a39016601e406b834315ce01146da8ac71afe2a4c03f808110c60ae400e87bf01ea24ec02b813d1062024406880e311ea01bc2d2401d811e15b46e380db1c6a28dc6f38a931522017a00dc00900762f7c0078c6718aa29945198023008633846bf8a3901b6) (q (ReplayFast.packedGroup 5 0x1ec000832106d6000c1aa400180022b9c001c003146e002c002847f00f6031c51c828d146e000c5098009146a003451b807b000603140638a39051a001c00e80de8003003c7128003011e01ec51c8a37142615b46e38db506ae2f7c18d80051946030c2b88de70002338400886c50ade285c06d8e35001635a402087770c762b1c33080b5128a218c00c8639122635fa007cae700f628e41468db506d6023c43b806f001e000c0058a36801f35a46bf808f0ada371c51c857100f612c43298ac719c200146518a3714260d5c5ef831b018600443628a17122618e400c8de7001e024c4ee87a3000600146518ce10022046c047800914022b6c19d8a3518d200146518a37142628e403d835717be3384405801b15860162008ca370006284c51c807b06ae2f7c073800918d1003e51b80031426135404a400d8066109400b4005800628dc0058024800728e423f800d006e0c8451d8023004228d451b8003020e00141a18025072e040451982a3001e05e4256836d11da23cc3c48013146a1e245198767020e009451d80b9022a00444f6890d10ee0fec1e287010829004e1708a0313f627fc05883fb039e004c198400d800a008c0108a35146e000c0838397006e0c8451d8101001a003c00a8ad3080e0d1a009c4450c2900160118a33000600940108a35001e05e44d680648007007c7128037064228ec2b68db50202004c0108c670046314c10b8a351466162c5908763001a379c1518dc7001e00142568ce100f6328c58280c9019e0a7c20d856f0d8a13d424a820103e607dc71a8a1700060a7408d864f158e19840138bdf14ca1cec04e808110c600a404984f2805338944a286710056103c0518472804f03041bf8052803f008c0108a35146628dc01b81010642003c0bc8789160e009c51d800d05460014256807b003e02dc05c88c10022243c23f8b0509ea0a7c25087d5081e00b200fca37004600dc08083211466003c0bc8021146a1e24583802714760034256807b08fe0a7c582801f05c1009e51d8549022628cc0548699023d008e00788f9006d003600982a3039a003451d800f00d612b41cb829f006e24cc09e83491466009c0078179004228d451b8789160e018451d82a3001e0d0c3cf84a1081e223a010cabd146d007e05e862b0069004e5098a36801f0e5c51c80e9147628dc55e8013004a003c01b4013802628dc15180e9147612b455e8a350f1219fc4e1807b039a11fc064803712660cb41958111053e1b7401c8877016615a2009c36b00f5003e51a8a37001e06a42cd80131465003e51b85490d3e28d43c489c100d2140c5198a35072e270c0748a3b11f2) (ReplayFast.packedGroup 0 0xa370e562b9c51b8a131472))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800080400000000000a0000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800080400000000000a0000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800080400000000000a0000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 159, 206, 215, 231, 235, 251] 0x80008800080400000000000a0000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
