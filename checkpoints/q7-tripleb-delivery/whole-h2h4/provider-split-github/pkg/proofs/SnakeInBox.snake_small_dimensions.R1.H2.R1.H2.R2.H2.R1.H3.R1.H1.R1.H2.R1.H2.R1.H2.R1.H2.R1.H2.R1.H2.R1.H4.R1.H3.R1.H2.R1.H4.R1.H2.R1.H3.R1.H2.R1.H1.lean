import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045f8b1)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc3d802fe)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x10116f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b806)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61b435863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12681c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21742d81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f88e)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746689d)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcd593242)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61bc3584b) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be344678cb)) (.fork (leaf 0xea1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1da1c43684d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x202304588a1)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x121812)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda19431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb035e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba15426845)) (.fork (leaf 0x1822844e891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x10aa13) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ae27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6565234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xce595242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xee1bc33847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xca58d240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2bc4f88f)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc4581300)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcbd9031e)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1b432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x122814)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3344684d)) (.fork (leaf 0xda1a432825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc658523e)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346284d)) (.fork (leaf 0xca18c22825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd1d9c244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f80e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0x121892)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdc5b124a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x13a2544681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8d6a236)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c658c7)) (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758723e)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6d66234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdd5b324a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c678c7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba16c2684b)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12581a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x10218428821) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220430841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf222cca3d147e29fa21fc825111110ee53981c5087510f65388901165e23ea1e1c3c314dd10ee2a5853e887316642ce8437939e1c5c21ac9e7107e26d2214c29b0af9024e0498a6c88430ad413d441f8be6273c39f441d86320c4c127441b8c8629ba207c4890922022c2588252881b09e43cd86f10dd1102e09c84a0880b29cc3cd8401945a28421f6ca6d025a08b21edca69050e01e406243d98f0a1e2c1e043d7850e072c13b43d5837e09ea1e9ca49144e276c52e43d18fc21fa453f43cf913a225c12a43cd8ada14da1e5c95512ba29fa1e0c90907810f2649d893314fd0f1e20983f9078b0e741cf824e8787084c47283c1921a09521dfc6a914d10ef6536856d0777024411143b98c8618fc53480c9076f03b40778252876b2b3c3d543b3947628b429f43b1916622dc12843af94da08b455d822885fb18fc17e83ad882629a21d5c09114d90ea609d80910ae6088a109ca6f11c2084c47243a786de0dd412943a59de23c02173c2e71aa10e8e1738d4e87370b9c6a6439985ce352a1cbc2e71a910ade15b8c68872b0adc6334393856e31921c8c2b718c50d8615b8c6085930b2462d433585923162199c2c918ad0c9e1648c54864b0b2462942cb859630f2188c2cb18750c3e1658c38861b0b2c61b430b859630d2184c00b18590b5616a8bda860f0b545ec430585aa2f5a181c2d517a905860b08bba859b0b345d54301859a2ea2168c2d117390b0e1688b9a85772e3415d82c316fd0bfe15d8b7a85fb190c31f82ec85e728b431f87aa85df22d453842ed94d200fc06042e98ede1bdc3a242e79a8a00046a3402981be00a407242e39302260c12842e18e8e1d14439833b0bea00fc53442df94a626c202cc33d00b20d1216cc74515fa1d0a16bcbb3176a0b4e3208a6e859730c413c8c328593313c628813b827629b2162cc3f15663102160cc6b0e3231b215bcc5d0516317a155cc1d18362fc45558bf280172f7c00582c705aa305c1558bcb17b62fac00582d502c2305c1558c1917fe30045f88bf317ce2f6416b8bc8855730245e08aa91785002e16c82df05aa2f741638bcf05a62efc1668bb105960adc16082c505920aac0058eff1dfa2d02005c00b169d0aae1558b5c85930b245b342c5858a2dd2160c2c117090ade15b8b9485970b2c5d142df97be2fba16cc2d5058e05846018c0517e22fcc5ef8beb17b62f3416bcbbb17662a8c5da42bb85762da412b8b6a85770aec5b642d597a20a045e942c782c20b4c5de416185aa0b5c16382c305762e3c5c88b8916fa2dfc5bc8b6d02c22daa16bc2d1173d0b561668bac85a70b4c16882cb17410b4e1668bae85a32e5c0018b98859b2e941308ba685970adc1638b92856f0b0415b8b8285830b141608b72858b0b241628b6485930b241658efd1df62cfa165c00b16990b261558b5a858f0adc1618b80856f0b0415b8b7085830b141608b62858b0b141638efb1df22cf2163c00b16950b161558b5885870adc15d8b6e856f0b0415b8b6085830b041618ef91dee2cea161c00b16910b061558b5685770adc5af82bb05823bd47798b368583002c5a242bb85562d4a15bc2b705763bdc77a8b388577002c5a342b796aa0aae5328b50801729845a1400980122bec00542a180122be4005429b80122bdc005429580122bd4005428f80122bb4005400780122b4c0054005800a2a3c003428b800a2a340034281800a2a2c0034003800a2a24003400180022a1c001427980022a14001426180022a0c001425780022a04001425594ce298c53d425394ca298453c425194c6299c53b424f94c2299453a423f9486002a11dc9ef001508e64f6800a844325c4005421f906a001a10ac833000d084e4188006842320bc003420f9056001a0fdc80b000507e6400800a83eb1c3400341e58e16001a0f1c705000d0786372800283bf1b8c00141dd8dbe000a0e8c65f000d073e32e8006836f196400341b58caa001a0d4c6250005062e30f8002830b186c00341838c32001a0bbc615000d05ce309800682e31844003416f8bc2000a0b6c5df000505862ec80028293001c2eb8004828f001c2ea8004828b001c2e980048287001c2e880048283001c2e78004827f001c2e68004827b000c2e580008257000c2e480008227000c2e380008223000c2e280008203000c2e1800081f3000c2e0800081bb00242de800a81b700242dd800a81af00242db800a81ab00242d9800a81a7168c00440cf8aee0022059c527001102b621b800881570c3400240a986160012053c30900090296182800481470c0c00240a185fe001204fc2fd0009027616a800081370b440004099859a002204bc2c9001102560a480048117050c002408982820012042c13f0009020e0888000810302b4002407d8152001203dc0a7000901de052800480e3028c002406f81420012036c09f000901a604e800480cf026c002406580e20002031c06f00010186036800080bf01a4002405d80ce001202dc06500090166031800480af0184002404180be0012015c05d000900a602c8004804f015c002402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x111c16d447592b6259c1ff413584f2057c09a81148013002423a46a394d219ac2bf45499482102c5364529850e0f5225bc507052a12dc1bd8528877f29a43518b07077d14fe1398abf04ed052e14584b3025e0684090814a8a7729cc29f8aeb0a75039e2a480e6815f0a0405745378a6e29ca386c001101d1c2e14a89f08b4f0a842d340c5818a29a2350c6a114d11a7e34f8a688e131a8c534470791ce29ba382c90114e11c0e47d8a708dff240c53846fb91c629ba378c00105b51ba64728a6e8dcf09e408a4441851e1102372c26100e503260648a688dc7030453446e1818629a2063c0c714d11b7e12b802c8dab0a2c0a546d1852a14a2035c00300d50b3e13c86e8844f089c5364229845229b2112c22514d9001e00382ce845708ac53646cf85422972366c8ff14e11b2e47c8a708d8f284c53946c5942e29ca35eca0f14e51aee50c8a728d73285453946b7942229ca29cc53914e516be130862a861f00242d743058e2e273c3a142d1861e0c146128c1d18361adc1828c250556306c60e8c270d9230246068bf717be0b4235bca6901e90c1618286b70d720c145ef82d117f22f84181861705ae0c04161862105fe2ddc54a8b788d730c145f98bf717be0b4235bcbf117ee2f7c16846b5837e1ace157827c8d5b1e441e046ab993a1ddc64f444f889e093a354c91d124229fa353c05d04a51a6e4dc8b23136118863108b8a8a9b153476246958a9a3b0a182c30518250b5e16b8bb68c2f185c5e246938076017c19f45bb846608c412982eb0b760d12348c31d0642279c4d8468b84122ad410646898a2a141c53e46879b6a0ddc6db46639c0e243c70440a5867a029419f4661800a094a32fcd2b056634a232eccff19b6338a32dcdb5113e36da32cca73134626945084657827212a21d6c34515260d02176c3ad05d919561e285428ca729b41158223095201b42db465193921832327c59504f9193631b8a6e8c8b0ff456f83f68c87279c2dc89b08c83242c4838a7e8c7322d445c83cd879a29ca314c2eb09621232313c63f0c86189653480c915260312311ca150bc722d453744f994da08bc11543098e3a1c8c12842b3856629b2165c4f914e50b260ad8272858f1cc43998250858b095c2f142b78e5a1c9c1284161917e22ec128400b858a188c15b82c9059a3134165800b17be05845f3830905562fea005c30905560b1c5ff8c15001630ba311c2c118ed0b166448c870c460b1463c4623859a312419a839506230b0463a42cd8622188c1828c15059a0b1c600462398560c146088c09185230745568c1a860b0b345fe8bdf05a30aec5f142cd857605845f442bb860a188c31282cd05a2188415d462585ae2ee2311c617178d18865c3860b1711187e69b80071a7118766b880051ae5186e6bf83211b0110c671b84311c7115ee74c85011d3515362bd8ec10a9a3afa2bdc57b14e50c1e77082a11dc50b5677480091dd50b1e0b08bed05aa185c1638bca82c30c1c30d82d702c1186e30b8bc885af2ecc16b8a69010e2ed230cca711ac6209c6b24223844629b230bcbc101262f0a30acc1b183a1b6436982548c27095414082528c2317bc3a3460f80020c6c30745f7914217da307c2e505b518364dc8b25136517de45382548bc3104c2eb45df8cca17a42f145dd918618d431545db8276024c11145d98cc6199412845d790a2215c1fc44bb9cf612ec73e41858ece078c0c282548bab29bc2e98b2d11cd174e46f8a6e83c71d8c0f187668ba30e3c1c282528b5b29b409885ac8b9f29cc5078b2d142d08b61168a6c8b9b26cc58a89ba8b9710b41fd45bb845e08c411a8253070216ec53e45c98382070c127408b868a016424884890156022a2e3c3b70072030a045c08b04a517162cc83fa89df028412944e789ce13bc53e45c38462047c10645c1876e094c01c80ca8b7f074c0b48599055e09c22dec137044516ee2738383068916e6427885504a116de25884b304a516d653788e5163a239a2d9c3a7067d16c64708a6e8b5b08c411545ab844608a404285a98466094a2d2c91f12460952103c207153e082a2d1c4b3024212322d0c4b30242123a2c6c4ab1572129229aca6d0a6a14bc11145858db61b7453f457f8c6a1a822bec78f0f1629fa2bdcebf1d8228bc53745798ed62c0c3b44577908a26044d9457591fa29c22b7cca3197115a6677823719e115964748a6e83bf154c10541dd83be07722afc71b0de61ba22aeceab052a3ab22adcacd04e5155e15780e88aab0ab42394551857203a22a7c255103623a22a4caa701c515065098b19143114f66ec8dec8a671c5c4f3883f093d14b6721828f1c89149e4f389bc8a473b2c2914525856a038a23fc47f1da9148e23f8ed28a23111421d44f98a822b2c29b44f184ea2b2413844df8fb61c84264c74103ca1cfa263c72114aa26e2262c6630c55130e4118900887729cc2b6843a897f279c4da44bd8e261fc43b8876a89731c5c4f3849f936e2cd44da449b8ee21dd453f4493852a124a24cce7b096a39f2249c4e5095a140c29444858e9e1d5c3a0448391262c144484481922e29fa23fcecf05363b4223ecaeb07fd11e63d0879f04a111be467846e88eb294452f446788ce29a2239c1d704e111c638b89bc83bb077439f446f919a0942236c899113629fa233c6a116161a7a230c73f1622) (ReplayFast.packedGroup 6 0xa4c14689cf05d123f60e981d5049d07260e381c9049d223e4468b1f111d23ee146814f04e914ce4e78532917739ac24c87b71ce63a0c45d48f99aa60bc46aa48ab895e22aa47ac6ff036a1b2a478c291050629f2474c6eb059d106e35c8b350d8d043e20d863f0dc5042660e8c1b0212043c12948e7859e09420d6c1ad0da11bb612886ed059d23966ff8e1291c701d437241859c26388a0a1c143027e05c40c248e182ca09c2405c0531015237e53888230dfe087c44948dd855e11ca46dc3cf04aa2366411889282e71cfc0b9874491af270c4e68a7e860b0c14469cb0d0e8123367318e731d0522fe21683f691771f3430b847f0ea20c442918394915712b453e43fd87fa2b8c1fc48a7999a338a451c8a1163e18044f3888e914318044f3888c913718dc2d748998bda094244bc82304a9224625685090951222e53883c104aa208c37f46338c6616ba441c271157a09da2a7ca6f07860f0431e854e90f7192c2d745058a0a138a434c283054609da41cc7db1071219615780de90af01f403b80c68477094439282c48473260417182c7058908861108a7f047208ec4da48438faa20e638987ce906f17ac16247258e521c94128415782ae093a41ac2ad04f920ce444888d041e0612418c5ed058920be2248447049d117e4c2845f14e520b6395882b93ce26c2414c33f15ae0d0a410ca6f103e0f4a40bc7d50e421f3a409c287037e09f2407ca2b0d6d20361698a68889f1c844e489bc889b1134227480b8062054436f480994d20a6403c86e2826704cc373480788ba116c12748058342068c12948038e42273c3064801855a0a340a7827c8ca31c8432847ff94e628a44bb86b68fc719d42d7432f865e0cc412747df92fa25fc12847d9904a1c323e8c93f14dd0f4e53789390b610a864a082a10fd20f4a3acce5d1ce10e667298e2f07311d367058e1c8e9737846fe473d9bc237da39bcdbb1ba11cce6c88da48c3f36446d5461b8c3e186a398ccf51a11197e67a8d0e8abb157466f461d9992337a30cccc919c90d861b08cb885830b0464a461398fa32522e3c2c1191d0e5e63e8c8e864f0c0432f8dbc86030c0430e8da68603171c1808327072e356a2e3c6191b250c062cf83010e9a34822cfc57b0e96342a2bdc55f0e7a33da2afc55d0e6e33822aec55d0e66332a2aec3610e6232ea1b0c32506c23292192c2c1064a3242160c30b058231fa20ec01b0032171c534402d801e003412b8051083a00b2262c38f114a22bc1c28612874b233c31982610f3a192c262427984f225fc3cf855e837b167c0de42bb85761d6216bc2bb181a0b5c2bd8c2286170aec18583a5181d15362ae854c8e9f1d3c2a647558aba1d523e6c74f0ea91f2e73c8e888f7f39dc74447bd9cf23a1a3dbce771d0d1ece72c8e688f5f396473347ad9c4e0e8a3d4ce031c311e9e7028e168f1f380c70b478b9bb237ba3c2cdb11b8d1e066d98dc68eff36cc6e4477b87263672173cd1505cd1de668b82e68edb33ac680476b99da340a3b2ccc119a9002e0058cb08eb7002c6574759981a0c2a15dc75905762f923accbe117f10b5676c82d4872b3b5c16a43359db23b72188ced71db90b361668c9885ff0b3464b400b859a002c64d42d185fe3202166c75906220e5419a82d1059a312a3acc2ff19091d5e17f8c8285ab3b6c16a447f9d9a11fa2a6cebd0a991d5675d854c8d2b3ae434a47519d6e1a522aece970ab91d3e74a855c8c433a4c31046179d221882296ce8d0c2d0e8e71a83a2873738cc1cd44319c6214b42188e3c8a5b14b4724465f9b46187630c8d8e872735841c943919abe0e42199cd5d0665186e6ac83268c330e5c30d861d1aae18646b3461d8c3a35d230dc61b1b050b9e69382e6861b349418643039a460c0a30fcd1f06010e5e3a683970c3e347432f8d2c8c3f187c69d474d9a0e1d2e679873d99ba1cde6638733996e1cc66508361991a0c961608c7a8617308416b42c18af60b041b083251886307c18542c1858231ba2bdcc0b074b2f845fa42c396f20b0a183cb7705850b561d282d5060e3b9a16ac2d51ddd0e961d2857b060e3b922bdc2d51dd915762ae8ea90af63a822aec55d1d6518863108ea70af63a7a310c55d1d61185e30b8ea50af63a7230bc55d1d5d0e8e1d184311c810e8e2968e4c87370e6c2188e3e873714b47254399873210c471d43998a5a391a1c9c393073218646b743998c3a35f21c9c61b1b150e461c883930c3235b21c9c61d1af50e4630d8d8886670ccc1c886191ad50e4630e8d788667186c6c34327864e0ccc30c8d68866718746bb43278c363612173c2e7064e197c69a43278c3e350a186c3a3061a197c699430d8c3e3502181c39b0606197c69843038c3e34fa180c3990602197c69743018c3e34f217fc2ff07260b44623833285ff0b0463942d785ae0e44193830d18890b5e1608c7085870c0c30b82d706020b0c17f86208beb17d401f8a688e4f25fc37a879b059d13be71684151c550b6e4b38a70818700041a2805909de0b6a060ca69007a030c060833b153a1742352c04101de017407f8a69067e105435245df861216e412886050bbd188e2a585610c4516ae2d58a6c8c630a14092820a8c570984318862a822b09e4224811b022918463b9861080e7098404880728bbb09842ee471d84ae177a387c00105ca))) (q (ReplayFast.packedGroup 6 0x14e02986de95d70a2413f8a7c95d30b8c35e4951900e2542573c97714521aea572c5f30bea0cf2571c8b514e52b862f48a60859f1bd416746658c06199220dc41b14e52b7e3b9876895bb0abc1d74a37946e1b3a474c70111d1114e0eb854288a31144229824e8bcb17941624adb885a100a277c4ef0f5d2b666c68d9495ab0e241c68a7c95a729c43318a6e95a324f45374a9b81ca2a6c074420980ce01b41044acf94d201fc3124acd9c1e14965248e1f0861020602a852480f701ec040820880e301c403e82089597007c00b8a6d055e16aa46fc77311bd1ab664e8c9f0f121ab2564cc1d183603ea51aca350d9d06166ff818507350e366da838d1b6d22164428da0871336dc1c48db48e9b36d45728db687331d341cc48cb919629c2446c9610c12223246cc95b11b12af64b08ab7927a24c207ac0f50da629a2559c4b302622472558c15502b2093a557c3b11135041e4558107021a16da556cce319f1296e5348bf314b5233630b8a4511992aae01b8aa98346061a553c95b14e125d65168974954b25d453740098ffa00222d4c2310b51028e25080a3095123264ef89e50c8114ee539856d038a14ea462c8c511920942551c16b001a0c8c01986df049d2a863038715153b17a416244c1898229f254cc7150e391ec667787b119e12a0e54184288b6713ac2d94a8589d62a12349c0a50d26094a54bce131d06388c739839b152b29147314a93826e2472548c63b04a92a3e28784a0951b143c2544a8b8d0219fc1284a898c6a20641284a878096039a406c7d70c7e1a82043c08710192a1641480390b752a0e4878a708b670c5c2d94a818072031a53dc11d0409089e536822b154e089a53cc299040926f64e789bc94ef0a7c1024a758072094a535c0f1000d299e071806901bd29966d08dbf1b82196c6c687328cef19dc43d494394e615cc53888c70d71141637180710dc113963fa89428373139428241b3993a327c0d981b904a5022610280890411298e07880f314f9298637e89c90e7d297e3fb8842890f12c4175848694bb07bc0f6848894b70c2c4c749d18a96150a4e3c5950ffd22ee14582548f5b29bc516897a8ef729bc4b986fa860f0c1c45d474f860e1d3a277c4ef0f590e664e884ef073114b6183852c886313bc2184757938e1d5a30dc8f90c350cce47c8332872323e41c842ff91f21dea168c9c705fd0b0e4e382d085830b0c4e382c0859b271c1664301938e23e416183008abb271c161855c8abf271c161855e864f0b0c4e388f9064e37422e3c2c3138e171a2cfc9c70586167a2bdc2c3138e15ec6844361938e0b0c1b04325938e0b0c192430b938e0b0c18542ab938e0b0c155476580161d923e6c3070f991536183854c8eab0c1c3aa4621860e188230bc3070c2d1ece4e887b28f5f27443d7439b89de0e6a1d1c4ef1c520e8a524c9d11ca929164e88e5692a719ac33782508b17254c36742bd8ae2142c21782bd0b160c3a521c66b0cde0b8a520c1370dcd28ee15785289467134c280849e94631f5c50a4a2f82be058c1274a2394d2104c4914a1d84a616dc175848a943304e411546658cca1cb441b4a1782d205ac1274a0b8ad233f23dac6110bde1dcc50547b18f6a1ec412a4a158fee1cac3e74a138df62c6c3744a119182230c1284a0f8e8e282e5878740898b36d42628db6941329a420980330dc525d649e8974940b00cc41442fb85f61bfa501c59d14aa14fa4ffc31b063e093a4fbc2870a7d27d652a882c93e730743648c1a93e339ac73749ef8bd21f9c39f49ed855e09da4f4c2c3138e0c94355856e93c30dc41b98a7c93b3256c49842d385e20b4c2d849d7810e16c2063ca690dc22a7c063491b923629c22fcc5f90bce0b124dbc07f046608324d7c125007a13fc0c3478d8f1a3272420c47f0ea2148c4db483b90762104128475b850e165429f400b938e1d6c4eb8c8b13a626bc00549d785fe002a4e9c1a518f12746727845f1ca1271e61f812718810c1e4f38ea285870b0c2fa83069383252453449b79dbe0b524d7c2d1059923ee15a88fa935701a403380c4934b05644be499b82b6265e28684e28cf719ec418c6031061265628684a0806305640184047808e00bc36f451b8a36143c4da49938cf6180c162498f983a03d460d49898cee19ec12849858ee60c1638b830492fb0144018c0310dbd25ee53782f112eb18fc2d84973960e15924b8c21f04221bea022c02f008a1b7a4b7c50f09c525b64e7847092d705944b3c2b509e125762808309093d25662f989cf061213224abc9e70c1222224aac71712891bb612882b70e021bb24a8c2f90de125264a88a6e8a8715b42a149458ede1bdc1748b010e8d238e2db808d811a238a470c2ad11c1240e51f890291bf1dbc12a41b58d96237c37f81b504a9250e3b8876692831264741481190221c3249fc38f067524de7378e8085af379415dcdfb1c1d0aae15d82ab05ad24b618f831b039124ae6ca8da88f1332743c48c9e85e71f9c1794923818a010437141a5993a069464f492191ae1d0244ec89d11451bb617186ec923f15cc2b6841a923b129456d84a89237243432486cc9233397c737491780fe0914345491591a61d0a489c311072923fe2a585428b4b260447f41d19c0e169470441b783a206dc374490393c60022480c9cf136523fe40a870c8527) (q (ReplayFast.packedGroup 6 0x18243fb89650ec620cc0f085b8858f17ec16385e504a12f1e09886d4935b269c4d686b68cd304944f4404394a62144334402f805e010a5e2c8a504a92e6e60d8ac916f6094a489c47f0a46244a3a8c7510a4502b6059841114fa02b41fd45458a8a151c53e49e98ac228a424448b98bba0b8a39bcb9b17be27a2183c8b9060d197632e87368f1719743c5453d8cba14f2160cbdf058115765ef8b9b0ab9157e5ef8b9b0abd171e5ef85c68b3f2f7c5cd859e8af72f7c5cd857a86c32f7c5cd8360864b2f7c19242ab97be0aaa2b7cb9b0add1d965cd876480172e6c0058cc119ad11fe45c847e8a4722e42914bc38cba37525e0cb9b197d2efe5cd8cbc977b19746eb4bbb8ac2152c35b45bb845e104402c85ba977308cc1178bb78a1616dc2088058976b135c5998a6c93b321444ec4bb392ca1814444404380861b7a5d8c42d07ed2ebe47980ae806b00d401640e1811e03825d6c03516cd03de15480f715fd1b9e4b28956825304a437349d9927a296433989d8864f296433987ce819f1224067848c86032e6c32e8bdf06021cdc5cf8326908322e43aa8840975723f44004ba98ad233625d3ca73117a1ffa5d2c60913ce1d9a32fc65f06052cde3cf8983166d2e8e28089b297430e9c4144b9f8e9a368245ccec70fde3b2232eca6f1b9629c445c8dcc849b33a432e42498e4a1fdc3e74241848229b2099c24d0492094a08dc11b02652e7653788b1127a1ba25cdccb3039a32d2505ca6d19b6339c5054b9988260fe25cbc1010c0e2dfa5cac2e50923124455a848c972716a43454b9188262e0a5c7c59d0b2a1aea466ce1311992e3654a8e7282bb17d419e415782ba055a5c5c7310c3516ce12980390b65214e3388853154108f6677823d19e12e261578882970f22d45384b85885a0fea5c1c42d07fd2e065ef8c09131e0c925bfc5b9111d2df645a8a6e96b728445374a5b8b5208b2185cbdf0616296a595cccf19c62d6a4f9ca491b59233657888cc908b2114425825090931e543cb8250848b0e9c12289e08ba729bc2e98b2b0df50c2e18582ab13e6302233dc8490cf52a2604386fa8b6b29bc3bd8a890b691026212840907f525d6178897496f7010402e8340804f00ac013834096f30bac3148ab509211046203841096ef36d42e88db696eb0c0c67c8d0c96e736d42608db696e3149472f43d5850a0f5255ec63d04a91af655e86bc96df06fc13d497592ea29ba47cca6f0c7e2c5a08ac13702290c0e47c83028c3723e430d430d91f20c323bcc8f90ef10b9e47c82e6860323e4180432791f20c9a58bca6f145a16c255ecb170d7519a63348abc96db1cac3fb876696d7113427584e296d30ab41384b67809e1b7a10bc21b042e1a2a5b2c28510691a86534894d0be61a82363ca73145a22d4363440194e622f42004b638fae1f3a5b0c1230966123a5afc6631be5261e280898708be122256fc60115bd1e4664e8791193d078e30487f703c52d766da88af1b6d2d6e2b48cf896b3237c16c4b018e8e2c043a24b5788b2222a48dc91b11152d563e987dd14fd2d4e30087730ecd2a465488a6e96a3295c5a7c79914bd2d3603f80ca810b29b41578229010a088a5a5c23104152a4654883c2903b29bc484881c96931dbc3a14b4780fa08a2565c08f15952a3e09c8a8e968b08d41178a7c802b005400883c49687023c54d462b8c8e18aa5a0ca6d046204c4113479b8f361e741284b3f8286228a59eca69050e2cee53480ed159d2ce64f584cf1371102e28c840a966f29cc46886bc91f3346c14f8d18859b23e41668ac519250b361668caa958b327464f8ac5191520de337883696670a140ad86b4965b0814594cac704052c9e53482870a092c9617a86f0962713ac172833c92fb209c17c8888881715b4205470382ba25f2104c6750cf20942057c6350b5d01ee53886cb16521c0a038c07100f6082405749bb93762c4c4d84b238b32059413e4b21851a156e2ad8274963b10543744b1b856e1d8a41ac1bf10692c5633387ce9623383c70886631be61cf2488c9e708e112064888480961f1dbc37c8744904f209c53848d191a229c240ec81d0ef51c76088871c961b16e45504411882229f238ec3090e391dae3b58cdb19cd2c2e49c88bd12612c261438b05839609f2581c1d713d929162cb8a728f671584514853a8f5f19d433c82e2826b047409a43a387461eca199c3a30f5d0c0e181833285a30b4465548f9859a32b23d9ca450f6510c65228e64872710c47058e2087230e4447c83931b3d2abe1c88d9a94930e446cc4431886229221cdce2507351fbe2b98a6c853f0a7c3f78a6892a3004c4a84a9982262aba518c13d130216e4178870c9427199c518495d89d625724e3c599050e059441a4677916218dc33b400993ca00224d7c59d138d250e2b689428e2b29b42b98a188cf71c5433d4973853226ba2d2c8450b4925c627585010e4218324b1c7970c6e1f8a32bc56d0cad199642586649177180c54c44c1914a174445788ba897739ec73e84bb0981240e5098a6e843f258c4814211842229bc10f897312e102ae05080ab09451e363c68c9e8c271d5c3094aff811e039257ec81911d52b7656e8a6c95f70abc5364af98f3a1e6c42cc85b10b2094257bca2d0d712bd63cc86b695e728a45394af19c460e6a202ca7313061012576c6090ec5) (ReplayFast.packedGroup 6 0x20da57ac63d15e92dbe707839a91cf0ab45b748af8c2a0c92241caaf1b5911b62368482911f0f3c46d8601111d1c9639288e68b0b30742c28c1a872b1804457888e86230c441ca41b39b1a2fbc5e18db51b6e06cc399497997b637fa2f5ca69129a17ac29c47d992f21f625fac2ab072d2f6e6e18bbe8a9b024437245239cc239bc74286170a9a0c442918394977b00f420986e297530f142014b5d83de2b72296cbef17862d7439987b1171513360a784cc8a47148c29684991d012a8e41285a48af73804709455f888a152c29d41f394da15b40e2853b03e6089a1deccc50abe2e2c5d4857a83b7076c1de40f781ee22aa3e5c90d0e090e065a2838707011de62b0877a848b091412189e08b57007c04785aa877b29b415c83bc8ecf051409f8a908233055408c45fd886239cc24c8e830f962f6a23ec5fd0ecd0b1e33780f9058d071e49e847c826b11240e38134801f00440078aa287231de41c842e785ce0e4217fc77905fd11fe17382fe866b11fc19a431188fe0c423c5cbbd0f152f065de8dea977f2ef46f442d185a22f02166c2cd17810c36689830c972f32a45df45df94aa177a376c79b0dd904660e081188d771aec53748b3907e2fd226ac4d514d1010e45e804288771e6421d47d991661f62586c10116192cde59b8a7296a303e45cb4b338b322cca54cc67d16a11c7607c871c946303e454c4951802225424e3c12b146123a6221815309da25ba3f5c1bf138d03ee3f580fa8e231c444744b398a022ce22d2c8c10b492cae5958a6c806b056401a4731806e03bc0d1804900d5186e398861a919b37fc4664c2983ae272a072ca6301c92a1e0778a86984f0a344e5407380f201ca32ec7330cba379a5d6ce131be237fa5b2c31f175924fe01d893e946b253c51a4151829e2d920a6c151029a093a2bdc57b0c352eb60a88bac8997132c73d40fb929e28da070c0fb01c1309653681c503d608aa036c22300da08aa23ec41508fa2f2a5bdccf90cbd2cae66d8b2a931b009c5bd80e6931726344c5877a87030e042d44bb59be237ea5c4c28b078120364a38a7e8c9f075c157864e8a73203453444518a96114429c4b6f850a2dba439c66d0ce20942431c95f176918664398863093d0d760df8b8886b70d6c1ae80de8adf15bc30c4c23862a172a398c55d0ad21cc260fc595183d308674089138c2e14b44894c1f83ae2e2215dc2bb07352f0e6e08bc2983329cc1718c0c860f2a541834c1788be111460649cb95621aca1a3c413068d162e52389cb0fd6162a47dc30b11f62fc24abc96112ad30562d182529827307407f8c1a8237053408d4c11807a13fc20989ff068d303e0578250981b29cc52a84ce978b2f1430d45258572037a16bc2d70a4922a62188e72870b36d44548db6836722941c2861b03662f165f2873094cb36d46db8b5d17891d365e1874d14c90f5615783d49817140424f4c078216041a602c5010921300e53682a709f12ffe534803d08262ffc5fe4c019a220c325ffc80913fd2ff601e891a97f7329c5df4b31936a2cc44d84bf982aa045208cc11914812fde0d789e097eb0c8448d4bef9b7e2f0a5f6ca73145a1e7435b438187022d125f5c3970add2fa66f28dfa958f2b1c11244cb899639f25f3c56f199d261e4c389b497cb15bc30e46958a5a148e34a852297c7365c6d447839b7e2f0c6f246bb94521e0a0d9cc9d193e06cc14086ba97c337ec5664bdf9452286a181cd0d06052f762b78ccf19c52f6e30b884097b3156453e4631837e154c11a8630979f152c09284ff08a212222cfc59f0c35133614281cb179d132e26584cd04a5113e52a8977089d236645288d897af1c8424a402d806600b236fc0330dbd2ee614386b4976f0f244984bb59272211c49849638c96258a5a7c4170b4d2bee399865c95eb2434481491b88260cf226bca530801133e5398a2d15e90906677824119e110ee0e68afb04e1033e52a8b4e816702cc26d84d709e20abc53640b38876033c49e894909b2135c05988d107f102ce21d8bb514da06fc3ed80cf129a133c26c8949068a02cc49e8ae5129e251c48d8a7114da06fc287850b0e42136426d84d713d6171445086b505b60a245758b450536159c56e8227012604ec56f84bd0782248451f86cc937b023c129492189362482361c2af04e1177e23c8a1489ab17bc36183be892f08bc1284495907e26f2117c2570bbd033e06781bf14d9033e26d84d7019e0a7c3ed8272819f29c42818bb50876246c5dc84cf09aa12442588497095e125438b88b509b229b4113822f0b5208cc0018bb7083e049c0674bb988762ed438b88b50f6a28a43be491b8e2e135426784d90b7612442648495092e12bc2818a6d1772089a264c5f3139e13222ddc71713922c3a246ca7112ca246a067c9e914da0f042858503091212340678559092e2a442b28227103616ea586c0f916191d1e3b786f70e8d228e0c188a2887729b426b84d508752f563b985ef0e812f4e3c784ee93b3322c4ec48a1884e101c1fd4143828622825e8c949127a0fe25e7c2b50c9d27662e389d8979b181c1624bcb929224f41fd4bc9854609f23ecc8190fb1244e2a6869512252766355856e906722c44ec481f845e08b23c1c81f0b611df640e8a908d771df43c182548ae715cc2b686ba826733bc0998cf08bcb257c49841e18e56)))) (q (q (ReplayFast.packedGroup 6 0x7960f281f50f551ca6128883b0e5114b609884a8844b08945c542419b522fbc2968db6844b09041124c718a0612b464b4c61909a10fa230c127024a11822f1c147027e05142b0854b1522178c5394c358886136c64b47b1916a29c2112c7b114da000c11e825280fb22d453740538066014a034c06900fa08923adc1cb0eb52d6e0438b5b0b5d261e428871713ce261a353c5050d4e20a2617c2910b4d2f7e0ac8b20945725dc5154b99985e29c2563c9e716a5245638b88df122928ae51586c482a3054453641a185c629ca053c31d014d061e18e8b9882a316640a84121834204840c340e1983a038460d482d94b220b2452c6fb0ef6021c371452790a2149a2aaca2f0aa917ee2f385fb05891b2e38a86ca84472b1c1114377911222541628377191914b65f7852d114a36d21b3c36b06ce037a5dec99b158228ea3ecc84f0fb121d645a897717bd206e40d8874960b0a14582490194aa0b8c480496192c231d25a7c045049d054e0a9896e936f06fc14389b68fbf2d8456b87de95872c74178833c93a329bc09f8145078222d437d46238a96188c539423b84a2180c11d415d862e0572364c60b0c120abc06f42d185a2327416682c318f22b0c64f41bb8eee06ea167c795059d144e52a851281c31b24070486394de253461a41f383e629ca41bc1c513a10d861b08c7080a70044029409594da04c41138095123911462288a72858f22c4431411182220b1a380c7990e010a9e1538a6c866b199c19a4191832229a2394c729106d2cbe5de8a6895eb19cc59d4a2795ea29ba4edcb4f14dd1d9e0a387668a3f27ac28f46c594e61b1459786b68a831504539431386263212405c2b318c1091e4ed824686570cac40547dd8fda1f72039c1c300e51c0e19687028b17289c2c5455f8abe29ca4b1c8b712c5065e09d81970ed1235646a8632860f396c1834c63939e1c5c24f462d8c5a318a588c2f113ad0e6e588839a961f2c3c5394a13853e1f6c13b472593ce1252380ca5514251bbe38086ef0e49325e2558abb094d32563fc821e89bf273c2f984de80cf01dc0338224992308c40d086d4829708c40a54c8f8fb62b9439f4c8d8bea0cfa603c5b70921041e47e86b2820b041c60381050b6d29863f38a6094cf16646464181885a0154533417f830205fc3714c57888616641948c56991b0ca45d84c0394da0714601420b838a2d141054c899412093a643c7db0e261ed252dca5b14d917f675a85fc990b0be43874c8388be183a480c72112012fae6458c790d562faa549c56d1525314e3f38746964b314c12942dd85ba2c92640c25305d6103a63fca69007203bc370443f92b610fa63eca6d05721c521c1c2b916850e06118823307020e0c1c5825286f30de45a24c7b8c16222263bc7f10ff2190263ac83d1615014e517805298e716dc5e3c2530b522f1a1fbc06307ed31c6185875719262fec59548418c2e2102637ca7314ae22f435b4c6d8e262512635c7970b5d31a64e489b298cf024c3664905977229b2292c9650c9224120c9c0910a49038e0c980e298cb30244c785c68d4729a44a686a28d3f29a431d869e90831d5442087510b2e0c42631c6470b5d27061bf86d0883310644e04c6181261ac406f4c5f94da093c2e48137045531762c3858f14f9316e15788fd1105316645a8a7093370a1c0df89ec877b2fcc5348c09131e0ef22fece6b0bf913ce279899a98af13b44cd4c55942e2ee2274c32909d1314e2db82f709551a7e534894d0be61a7a3efc1230966122a2c1ca7314521f7a289c2e317ad01c60d5807089d3144c22184eb014d0cd63fb8838853b13a42c1829d066929e60928a7898a3048c1014c4f8ac206aa5b8c5f30e811f7e3ef86b68bcb22c42f2406f80de10a258ac13914d90eae1d58222961f11e435b4af794d20a645de4ae78ace08aa51ac2f90a91275629e878e8fbb275451a424586de0dd412246cf85ee0dbc1b6437d8b520df45a242478fba1b3a122c24704892a363b38bd5161e0952512c29f14491d0e3b9874294ef28b42a7457d921615f2200ce0f16e2092a07fca730f32295c20040718b5201c412940e181c203fa4a5c7db1629207e09c8a8c814f05942cc84e2813f029c04f43bb85720eea153c2a7103d1b3e4a586ce8afb241c1e085f10af9027e04f84a2949729cc3cc8af6944b2ca453b46cf94962894367493795ce29ca106c0790419092e7358499126d091e125824704a51e1e3c3864093e327c47404c4994da0ae4624444181e61102626c12f033d15f62be8740917f0ca445f407180fe01c2625c5f904a13126536856d0272088a50cca6d0ada2862556cccd155a0c0a623c6130d562fea622c8270d952d0e0768b42988704bc259891c835708c40918206834f069c0d582528deb22d453845978b2e295453942cf94721bd4167863f0fae04ec1da822a95ff03b457f4c4199f20c3261fc14b04a530f622f89b08487090c36a45eb94d219bc2f540ff81fe094a61bc30b186d064601e84130dc1038e0c880e2970329a45f98b809877370c3c54c398cb6363261bc61317f5261e4c389b092f325e47094c359522206c3bd4c21928230825a7c94d11f10cd62ac8b4e85ab0cd416a4c33908e29644da4c3191b20952617c6cd163e15d2616c7d7064d14de0e687990a6d30ae04980e8868f00f41a348378c0e) (q (ReplayFast.packedGroup 6 0x2abc6d7483794921dfa400ca491b5d0c3667d830c860733ec18142d185a233423e9c2d119a5002e168800a859b0b346684757859a334a39bc2cd0015187639b861c8c271cdc667430b8616184a32fc30b0ead0aae155861286c30d8432f40f981f22d6a38dc71b19a904565588114847700346604209841208ea3afc7130fe21f4c3e743ed862a2b6a0e0c3ed14d904760e0811c863325dc64640538632014a088c445106d0406080811089b30c8426c462b916e18aa35ec6bd14e50c8e191816b005d1c760088bce8acb25fc2b2469392be231449846798ac2247a33ac10f162d12563b58674887320fc4fa40cf8f5e033a126c1511b1a14cc2cc824d02a236346588533030e2344209843905b629c424a89a713ce2274482815b14de28b433c8a270faa31b446d424d8cf205446c68495049a117c389879914ae260c4c089cf1516210c3af8c3302ca0c7443d424d82a23634126853302b62412126cc8b05a231e41618cab19f219e454c8c0905562fac126839116560c3233cc99b14d90b9e60082e68ceb324c173449582a2363433a871313ce295424a467582a236342998bbd14d9193e52988471365133622f89770c5110e618e85c4832b29b466d85690ed905460a882cd05a2322c1618c79029e133453981950b3a29544b3419585a20b343ab830b17e6322c16182ab181231e42668a73196e0ad4146819505a2322c166875705560b0c63c83eb08260c2c5f98c09007a073449681c9066a23ec21c84ff05ca0cf20cacb23169a1c4c3338cd5066a11442ef87a1195d0546005864f198a29b467e847f05fe341464d87d519a6065452a879902a20aac1858c09066a2fca327ccd10ed6282c17f445190aa1c721f5c03302c60c7c5b3432785561d5a0caca73037e0a1c2ca880105560c2c6048bf308a21ad465587f7058631e466e815902aa0c9c65c415194da1d5c1438cab188e31e40a88d0309fe053c21b8973032a00f40a78287024225cc5dc841316ca216c34983eb0636064c08a4151829e00f43898799066a297c0a886790cea10dc171841312e21a4409086a6849b334c126445194e606fc14385950c9e34040b183c500e61142126cccf0499194652a89770ca11c76302871c90031d5c6238cab100231e265cc3c7078a32e2681cd0318f22cca64dca6d19b615a464d4d03988e0aac1858c090e022fca680c15f106933fe17583ac99fb336c536800b0ad21db267cc00b19a61daa67ac4ff024114c622187808a3b15842a58540815722d4538409f8156027c19d43079b4236a43a641859cb61e9c2778185060d13664f584d9093d130e2618a708a170ae42854433885a33d20dac413063a0fea0b8c17103690afe15f84330a390ffe1ff853107f5030e17280c299ef0c741e34cf580aa064a330cac91826198430a455180921542187c571061d33ce00f8017050e16a403f81bf0d1519de3cd867699db0abc5a149618cfa295c4b04ceb807e00f439f417182e22222674c83d111d135e53982e309ad1d363a68bee99cf06fc5364ad18056017407348cb90a2232c56889308aaf0edc2ab4bc393021832399cbef17862e7c3994adb88262b6a672ca6f116a1eb2670c2f9142d102e17c840a99bf29a403c8af6979f004c1728bce99bb0a6453981cd0c9e16540ac8155078a01cc2284c1f8f3621245398c1f14d923ee16682d105861d5c64588fb18f1335e18e859109c5170e14c85c28a7329a43398538822b23f408a824e99ab1e7c3fb894a99970a7c3ea827699930c442cd82d4998f307460d8ac901ea2dca11bc23714d9330e19485ca998323f42a64cbf94e622d45254cbd93920b6265dc2eb04a516f6536856d0b7932e603989fe86f70dec1bc4245829e259a106c245041932de3ed8c79029e239c536422f930208ba65ac0ef006e032a117c2e3130608ba62dcbdf18b51afe30486be99670bc42d843ab8fde0eaa658c413062a2e12657c9810c8519a653785d50dd20bc43344b4d829e10824c9c9770c1925ae2cc896a8fc71e843f1485b81da2d32396c72d10b6264a107c851041d32b62b086e89957322c35586ee9927282c60044d789ae29ca5c3ca2f16d106de10981b711bd149648685248a17255c63d80de8a07140c2858a7c93b3276430e478185ee12c464b477f8efe1e045cf8dac872f0c2c1cb46bf92ca1afa55bc83f111d255e02a842d01bd083e4ab89e7041e2232452c8b1156d1bbe6498bfa8dc32e1c2b945658202044c09e879f0ddd10562b2841511491a9e37080a50d4d114e222845299532ccc53642a385460ac453e4ca7837e0a1c13b42a985520392652cb790b51328e53788b10ac932864f388511369265e18b89969937339c67e4b71939e2dc2576c9e715d9326666285690b3d32364e484c683473234128404d809a068c0cf4c8d8c5a0952565cacb14d932163ed832698eb2954539417182e2224a193c721064d2e8e09d806c89a3117c2688ba28a3b1474187482d90a220b232fc55d0ad2197a515ca2b14e50fb611883ec9697048c5a54aa98e42252a510ca21147a106a520c2e31361265e275899690f713ac4b7483b8a0213ac4dc47ab93060b8c237887a8e130d144a483410bea0eb438440b389d602cc271478787b21e1a01dc03b15510b164138c96825329b409c8652822f045c09441f590b60b1208ec11d1481) (ReplayFast.packedGroup 6 0x329421983830a32255c19585b7105e12a43c08219187d019e0518a6d09da29cc52a879914e2019c2a8873113ce024c1c78a6f116a10140c287d70b1230640b68b7e830b028c0338413051a1072033c4ed14e629545388a6f197e1fbc45a84cf014629b409c82b9082600f427f8125099a053c146823704a60edc03380ca814706143f58a6c8093143c22187210faa04e415c8a7314aa1e645388cbf116a28b426787ef0a9226b432c80a3133a207c41384b3076e06942db80030aa2012404980e705b610f417483c0834b2bfc66e82db18f5061653684ed030a32941c18a6f14e629c445a8c42830b29b409c82b909da29cc52a879914e229bc65f88b5099e1fbc0c28a43102e1d7469385890126088a0c2c4ed14e629c453782cb14aa198c6ed8da11d163024193873718f20aac3ab876b16b6263c75a8e1b17e62e040d2839104b234843c28df10a7a10dc6c68413083a27cc12f818484b30b2c53684ed14e629c45378c09131e0ae463c8a55197e2fcc75a8b81055606946ed832716b61cdc3ab876b188a37c43f78da11d1604e47358e1b082614cc6c684cb01da019c0368259018931160108c44996736dc5b9890d0922140424f85b910f218ac0d4843c988b06fc5534679895219e455744cb95a6132a621ca7314aa29c465f8c170fde0cba5fdcc0918f20aac5f98d1097a70bd412748358886029e28780a689db1654276839d073e20d453644ed822229b2197c5191885054e276832f02a52eae0878cb285830b045fd4a9d8a7a1e9a205c45b08150b2e1658a71088a31aa165ca7114da31ac2ca8a9d0ca229c4635856d05960e7c1ce883480cb024403283ae953b1fac53648e98fde311464b489592b6209444a41db94da04e40ed411b83a6112408d4841888e20bc47e83aa82db1d740b645898cd628c22b5cc090292334a29cca69127a14e215fc5890ad60afa198c59911d20cc45d544cb9cb60bfc41b89f30a7a2f4c265471f8e3e2a72265ce5b16ee132c4204cb797de34943a640a789d6029a0cac00b032931965f98c64995f32dc5c548db90f632bc46d46d9983a1b6460d4d2d8e56279c59844bf8e5612fa433c31b10cd34ae2a58cef190134966048d249a5336842418d1c90cf00f427f82e51235030643380c09a4f1c845218d229a4b331c2cf4d2393060b8c2dc8a9c99eb365c6d4874c99e3376c5ed4cef8a962d8211bc28d007a33d20a4ccf1046e33ba0a0c021003e2dda09fc13f028229920a3c14702922992690c01700322dda051c6b908861fbc0514d1d97b630e46874c6b94e61e6468e462f8c8e18bc635499394aa264a0b7c505074d05b60b7816d0f9d22de31b88b71205335e28784eb19ad347e1e28110997331e43c48cb881d7023c07547338e66379268eca55145533f666d8cfd14d9184e18a8375177d06961938b5b1a32069463c86131491346e156827c9a332f9c5244d17998e2f6a68ac433049d344e5f788da94ef29bc45a8a76908f1c844e78a5513691a4e42386929887310c5924d1199f6184c6714aad89062ab2687cd951a1123ee5368d8d13e623ec67d8d949a1b1aac5f344019bf6100267ecbe719f915be5f3856e9a17187c39949b3999a26ca684c84311f5341e4ee89c31369340e66386ab0ab921063db8bdb108134060eb808499bb023c07680e8954f29b42d487148b5729b400b85aa8aa3006c00c83b70aa1232e55388ca95fb117c39784dd136123064608a2915f902fe4f5850d19b902ee05d80bf0d1533fe2db86e2943702ac50d4bc594da336c2b48bc4955b1a1c5ed4a978ad22ab2420cdff152e210267ecce319f715a45ba49858be2261267cc8b10a9d33a631588de968f29b40478b468a63143429843bb877629b253bca7714dd337639589b0900336544004cd5939e2f520c2cbdb03092d1e5a38a9a84e316541384c6d8faa31b2669c39717ca2e2c6d08afb198e0c022c8ca6f015616444e3882514e11646536831d08aa1644669859108aa29b40eb856d0002285c1cf88fe99a702cc5348bb892df05944b74cd19b2e187a364c0910d91203e4078a72958309ec56082768d9f146402a842d0d9d26f653689bd14b51aee4a686ba999f30ec657878a9983094c1d38bbf88262efa65ccbf517c932de3558be491f72f6c47d8caf973e36a2480c845120132962168a86992716a452d80930d9521f643e8db6991b014c1274c4786de33fa61bc36f05d60d02023c16b008d30ce17189f4950b0e045424bd9846616dc6524b978aa62f62371c44309210c2e1858bfb172e2b141cb4271856a09c2100c1fd04021b8a41aca2f050e20d22d0c5a119012fae17889d0979f165418f83c502212f061d38bbf807220a25b3c03900e12d362b78b75060626562b48ada926b0b0c32f8c7917e20a645a647cb926a24c22dec14f11cd115e22b82f913290dfe2868c9686fb29c432487ca83b307642de437986f20dfc2d4437986f20df2354c6a911bd2d6e3ab8a0a80f729c44b2807a96570e5c5f24b2392b633a246ec39d142e237256dccd917c9077e53e8b4503bd2abe2478ad7091529265368cdb0ad226ce6718c4085570aac5fd8b97158a2fd24bfc3271955241663c86ab186d12563b2849485cf1cdc3ab876b14160b9a160c327058123ee6e28bbe91b737145e0478b9b8a1e2a43dcdc317811dfe557877e9087))) (q (q (ReplayFast.packedGroup 6 0x2afc0b8807713d628cc0d2825b07ea0fbc1f981ff10a2019c539816713d628cc0cc8a71116a104c085898114a610145368a2d0fde250c24e879d0f36183c51781930086207c4c4848d0c0a0a2c0fa803f0d4d07fe5ec822a834b01246538a6c80ef29c453780c302e2019c53988b50826042c4c0816514a6059c4288d0712b629b409c8a2d157e04a43f7857112861e6c0d2825b0b0e0fbc03b80a3094e1bfc0498827121a241c48582ed1332278c3ad867d14fe0f4437b83d9135106965368049157e329a0b8c1bf14d9042e0338a7314a610140b3816517da190a061c8cb0186184c18a84130092019c5388a6f14da29cc45a8a2d02c62afc0af81710272146446681290f0215c4085825b0b0e04345178d150f7e296c1ed8093020a2594051410b8a3204e4434810b0a7d05c646580c30c260c542098a7114de01240338a6d14e622d45168163157e04e428c88cd02521fbc3708b8f140621a4085410d8b0e104c53682f90626325c1f3807682170fec204829106c61db2061c8cb0826019c5388a6f14da29cc45a8a2d157e265c59a8981130604e4061819d00d60c8442a85b9177e1e6c130838b070e1ae448f8a2f0a9212a404e84af0bae09a427c8c5c8187019c5388a6f14da29cc4cb81391306260459a88b5145a232c6c68049157e059c0b28d05134609a412d858f0b0e030c539849912ee396c7358983166a36842098e1b14e2336c5368663116a28b46f8824d1d1631e416182db12ca2c7c03b8c0915fe263c1558b5b18021dac4f98ddb0a7a1e3c27787b708660b541c186171d062e3457888e51a3a2f6c5fd8db716e618fc43f89d10ece0bc443e868d19661e7469140c3818621542dc879b04c21ae448f8a2f00da16dc2c682f5154d030e0338a73132e059c4d1826914da25dc55f80c30fde1c5409489eb14662f62061c19d00ce29cc5378a2d14e222d420d81ff132e26043cd89a30b0e163c12d826914da04e42098abf01860f9c03b80a3094e024c41382ec8187019c5398a6f145a29c445a841b03fe268c1348a6d0272030c17582e5145e02342db825302e2129a061c06714e6059c5378a2d14e222d420d81ff1466265c4c0879b134609a453689771196069404685b7092101ae4f3819b031e067400c801700ce29cc09c841302be059c51980c316a201ac1c782db12ca2efc0c989fe80d7279c01c84130c0e2d44444838f104e0cec0358c970942043408584ad095e11dc2b888ab11e231742d340c394e6260459a815f0f360b8c35c82610a9228bc4ff809d01850bb65d9850a80ef29b42db810515fe1efc06289ab00ee08b20b8c28b104e05c20d2cabf02be28bc4ff8c8312fa0eb4413860511ea224c0d284c083ff019c539899713021e6c4d1825b12ee104c0b389990f461e944f7873f19d62c9c17682010b6e07fc55749a98e82179c44549a394da012455f8ca6932f019c5388a6f14e622d40b38165132e01245368abf0b3a329a4cbc40517da190a37fc4a70952209c37f496392ee28ac57c8c6892c334a42c484ef0f6e10cc16a8ad30f511db63b68c9692af0be425342c793120b1a4a0c0931731244e21988e991ca1c9616a8af10e4923561c182d4919b29cc0e688fd146a106a37fc7ef0dfd232e0b280670a6629ca3dfc3a5045d148e3df85228a8f151c617475b949a1d6a45bc989116d031e0638acf14e922de30281f491633a2c30b481f90b2207a184c8590612207e4c48c4a8eb724ec3f48a368cfb19043f083d90e89196e5388909098510062008912889721ec22588da89d330ec667844b8cb62b62033c75b009329bc538804912c6019c4af867d103e22c4274844b103d13a653980ff14ae258422f8a6d197e1fbc275831d08262a3c4138851183226a44d1860506ed112e22588b68237236c27787bc8093207c024811b14d901260338a71103e29bc27488b1182e29b402488b782ca335a44aca73147a32fa40fca6f00ce29c4458885114b2207c07f8a7313021014545895b126224ec4998cbf0f321c84683875f08b121364f38ab68b4313fc2d0481f94da152c03381d70ada29bc53888b1182e16541f5865502be0472402c805189a094a3e6c7a70af61d9619987648ebb1edc3ae475588661d523c3cdfb027e1e0a160c2ab13a60b0239bc7bf0e6d1cc62be86f70f0e2c0235dce5f08621aec4a084330e611c965c687248f7b23943b247a9919a0e0a3b6c4a10ae222aa3b5cda10f0a30e441b47658f6e2bc43aec433171a1d5616a87259d061c923a8c4ef15e21edc5c6873788663a0c398c3110e4b185c1c143939c1e0e4a218c4310f791c7e2188e748d9f2a543de46bb952a39d2337ce011c2916266ff87a88aa337fc70a450f8eca1db2276c7370ed5002e005876a89971d943b544339d6a1f321dbceb50ea90e0e75a875086f710dc2998a44834b2d0c0d241138ce6232a07cc11301f101960328a6c86f3213444a433185563432196c8b714dd0cae6808a6c859719b446a425f8e2e1c9212cc6bb14dd09261bd8378846f0c5436742238886265a0ecc66f0e3d011e1968046830b088c536416d83b229b208ec4490239014e0068052820321540804153955a34a208dc11b08861664198801302a5019e03384ed14e629543cc8a710faa29bc45a84cf12c61ebc4c08248814723a4254406794da0ae409c80a300ce) (ReplayFast.packedGroup 6 0x1f7c247850305ca079c2b38add159602446408323049d06ce0d98a6d039e16741ae41b3873229a453681bf039e16740d987730bde1c5c1578a13141d0e661cc8a6d039e16741ae43999bb633145f882ed199a336c6718d0514da15a45ba8a6914de06cc6458c79072e0e6429985a71bca1aac6c6865f059a282c6008d29037e073c5298e1b0b3a3a2c24a876b0a7a0abc1778a130b7607443d3857b15e20e8c1db8a71091a27f436043b79bb634a40e8857b0f4e2bc41d18cc517e215ac3a58acd1be21cf424e8e6b115211da1ccc1cf0b360e640ad8a6d050a156a1ccca6f14d206cc18e82ef1bb62fc432f8cc5059a0bb45058d05180233346458c79072e1aac5a68d29039e166c51484950ed614f46d08a6d178a06fc15785bf0d8633d42788ac114261cbc6f2827f05121ed41cc8a53039d0e6670d88a114e237c433185891bf623945668b6f07460af425d83b707321cf42dd877d0dfe2f2c6c686be876f10c4538831d05de28a4730871f1d0613045e883c5076e33241c189f10c4113062dd877c859325dc2dc89c91221073e0d981cf13ce25dc26041cf839e29b40df85990591073e0d985fd14d229bc0d981ce8bfb279c2bfc977098113c62cc816b09e107a60b4811c839f166453681bf055e16fc17786c314261cbc0b58a71145220743da85990fba347c2dd89370efa095451e8a3f128e2c1c4e8849b132232f20d9c1cf03d2167424c8ddb17e2197c66282cd05da282c6828c01199a336c6718a6d0ad22dd46948a6f14d206cc02185951c363a2c72d84950ed614f453886630f4e13bc73587b708660b541c186171d062e345788df111c906ce0f4857f0b2a386c39b8a6f039e16747458bf11a0a376c299865f198a0b341768a0b180229b42b48ccd19b6338c5ba8d291812396c24a876b0a7a06cc6f28a710cc61e9c2bd84ef15e217f45668df11bf515fe39b8a6f03d2073c2ce885114d224f44f3871710a626ec65082e30e761ce4336857e8e6f2fc468281cf1bb607a439b81cf0e2e29a453781e90b3a279c45e893d10a2214c16f82e30cda24c44ad8a708e6f386c24c8595191633143558c7905da33341cb8b4d0cbe0b345058c010b3a3a2c72d84950ed614f4735810a89f3397c27c41e983d20d7453641e983d2386c0e78e8b17e2197c66282cd05da341424a8a0b18021dac6ed853d14de33346458c790d560e5c5a68d291cb629c46f886630b1223942778af10802169c6f24725824612cc5e3438f89321d2c3378af114e237c433185890e7a2b341cc8e5f09de0e3a0f4c1cf14de22f4534885114a624f44f3885313760b8c336893112b629c20e7c1cf02b60f5453641cf94de29a40f48043039d1c1e2758ac9182632ec67f46e39592304c69541cf94de07a427587171bb62fc432f8cc5059a0bb45058d05180233343558c8b18f20e5c5a68d29088622f424a876b0a7a3684534859914da336c5e281bf055e16fc3618cf5142605ac6f281cf1a3e36342b5874b0cde126472d8a711be2198c2c4873d16de0e4c19986cf1cbe1c7c0d2469f89de18ee57884019cb612643678e6b171a3a0c6f88400879f37945c68dfb159a06920f4c4430b3229b40df82bd055e16fc361827702d61384269827f0512228445586e305ca093c0488add03d2079c24741cf94d225342f989cf107e132466a8461079e18ec34f81cf12061c1c17889e8879f0f3c40d825485af0b5c0d246ff8782218a360c6631be237ec73585228d77396c5388df10cc61e3c4728dfb09de2bc456686ba834b396c24c81a48d7f33141cb8bc519b629b46d0856b15f603646da86bd87020eba33ec6670fee175a307c479107106ce6d08d8d05da33346718b751b2a36a46458bef0366331c2e346058f4207822ebc6490d821afa2d3cda1198a33d43558bc48a472b3445484990e6d142e4f3897710a2294c4e4847089f31c7c21887548983272438b89b8893b0e6456944779cd6148a215c6150c390f9e41e89e714a625b20ecc60703b10f66389879f0f422c643e48643161a0b8a187ce5b1cd6126418742c9850a0b221c7c4310eb21c7c61043878b121d444728ad28677386c3a8430f9bba042a176c65f19550a4673584bb0eb9019e3e98a0a809301245368067029e239a0c0c2b5030109a630f874d1bc9092e215858f061d01ae29e810a80cf019c539806b088629bc22f824b14e222d42028bed0b72279c4dd425b890613a2125c04914da0ab42ce8ca683ff25dc63441a59cbe3a0c12583b70c420e0c66441999d161cda0b8c7a717de13bc0b841938b3216744dd41718f6e3794219857b0e4901de03b8a7280d701240358a6d055a14a20b3c43317b623a2094c66d1149043633888a4801328fc004410b9be22582061c9cf108a173203bca53118e1af2035ca6f018601ac465806714e628b45388a6d14a62afc0b18519116a2334309812912861e7437089810ae21fbc18a8781027210140af816700ee096c1f9810d145e3454046881f091a0a2c660407780ce29c453988b514a610145168a6d00922afc0b18519119a184c09489430f3a216437089810f36159c2b883150826057c0b388690a7e0a444f08829007e279c51983ad05ca22dc68a406b80ce29cc4658a6f14e222d4061810b10a229b4516806b00ce29cc4658a6f14e222d4061810b12ee059c4288a6d0272)) (q (ReplayFast.packedGroup 6 0x7c5658abb13790c363438c3a85df1fdc52a8aa90f421c6c332890085af06fc13c42c994aa0f6419a402794da009c2af4279850a272a0d9cb410365079e6d08c0113e634740a48b7483bb31044ca830c83672b2c5bb418398f21aac595410199ea3792013c1b3004e1cac4f38b5314d206cc01381010306260423c8a4314de0b8c2ee809312ee117c536800314e206fc3dd8add04f208cc2d485b716f213fc1cc418394d206cc01381010c02295439589e714de29c445a81dd0f421e7c23c81e70b722dfc4128b3f072a060c4e3869110761ee43e0870883bb009c0d9872b13ce2d4c53881b303ba1eec13c41dd83661eec534802703661cac52a860d0fe229c464a8a6f0f8e17bc4e189cd077e1b5c22c81dd14fd09e65368a69004e06cc3958a6f16661f1c5ea85ef1342228c1df41dd943e286a013c1b314aa29a4537802703ba06cc3e281b3004e29a4537872b04f206cc0138a6914de0b5c5998a6c84f3264c4df89c5015629c463b898a83bb07743d0879f0591077652a872b12ee1a445148a6d13ce286c1578a71116a1f6436289af03ba2ccc5828b3102b2055442a83c517a21df42b2864312a62ebc2da41dd94aa1f6c4e488390b76254c3be82790d0a077216bca2914aa25dc50d87f90e561f6c3ee82ef0f8e16ec538877d103a28f44a38255093618ac65e86f30591009e01381b314d20b5c1c783d914d206cc5218a5510710e3e0138e8b17e2197c66282cd05da282c2768ccd14920e443b58a6d036629545378da1105a27d421c8e1b109e21546c6847913e60e3c1db8166871f0b5c0d9872b14d2009c4fa884f10aa11e46628bf105da333432f82cd141629246d084391b1a27cc4168e1b14aa183424c8e8b1cb613b41c8876b19b6338c536856914de322c63c86ab066a20e44e189cd072e254c7358be50e222dec0e884e91b2a36a465b844b0f4e13bc21885951bb637c41c74431998a2fc41768ccd0cbe0b345058a491b4227cc536856919b6338c645839717ca2dec22584ed07221dac2748c0914d229bc0d981bf14aa173c3e687ef1bce2b2c5a08b7714e22bec64a8a3d0b0a167a1dbc71d0231059e53681bf0932396c2e787ef15962d045bb8c3b14e237c4331878f1cd613bc3db8ddb02cd0e3e6f288e50c750b5e0d987c5004e3a2c53682d708be39ac1cc812509fe13341c7871d02310e3e5f8865f198a0b341768a0b09da333452483910ed6376c29e81b30fee302424c8e5b19b6338c536856914aa29a453781bf14e237c433188330f1e386c27787b708660b541c186171d062e3457888e51a522dec4ec8ac91826094c2d083b716810b5e0d980271d1629b4416843905ae0e3c38e811885af33145f882ed199a197c1668a0b1492368401381b3087236344f9882d1c36295439589e7107629bc3fb8c0905663a2c72d84ed07221dac66d8ce314da15a46458c790d560e5c5f28b7b09d236546d48cb7089610c40e2856d088a16ac5a08d2b16ee304c2cf8ddb15f6379416b4431998a2fc41768ccd0cbe0b345058a491b42009c0d984391b1a27cc536856919b6338c6458c79072e1aac5f28b7b0fee36546d48cb7089613b41c8876b09d21cac52a860d139a270c4168a6f0ff2173c3f78e1b181212647458e5b14da15a466d8cc517e229a40df8acb16822ddc5388663147a39ac2c287cd0b3e19721dbc7ef0c450e667358a6903661fdc7458e5b17e2197c66282cd05da282c2768ccd14920e443b58cdb19c629b42b48a6f1b42322c63c86ab0a660e5c6c68be513e62dec2748d951b5232dc22583990b2a29c46f88ddb0cc620cc2c488e51bca386c34f4399998a2fc41768ccd0cbe0b345058a491b4214cc6c689f314da15a466d8ce30d56322c1cb8be516f606cc3fb8d951b5232dc22584ed07221dac27484991d16396c52a8a6f14d229c46f88663106616244728e1b0ec904662228595050a046468f800d18510e3e53781b3198a2fc41768ccd0cbe0b345058a491b4236344f98e1b09da0e443b58a550b9e1fbc24c8e5b14da06fc5658a7116822ddc3318c3b1cd6376c5ed87a709de1edc21982d50706185c7418b8d15e237c447242d78b2a0e3a0f3c79f0f422a8c39441cf83c63022074c4eb14da110c5ec83ae804f29a40d987db14aa279c538802701d2073c3338a150bae18120e7ce5b14d229bc0d98a711066386c6d08cc517e20bb4666865f059a282c5248a6d0ad2336c6718b330d56322c63c839717ca2dec24184ed07221dac274866313ce37c43c784ef14aa2f5c6c68d951b5232dc22588e515e2073c3e48b0d08f216447358499171a1b3c6ed82d6839f0c742cc88331142198c17784eb14da0abc0df8a551776073a074ca551302269c5218aa10c1d009e53481b314de0c7417784eb14da1f6c15781bf0fee1f1c3e28b0d03ce117c17182610c6a16bc350809303d20ebc5ec83230d4a093c07482e5004d079e72d8a6914de06cc53888331c3636846628bf105da333432f82cd14162924536856919b6338c59986ab191631e41cb8be516f6120c27683910ed613a43318a550fee1f146f8878f09de0c742cc88a105de13ac15781bf13ce2f5c5dd8d8d1b2a36a465b844b11ca2bc40e7c1cf1be2386c72d816b02d2376c6f28dfb159a397c38f84991a3e1b3c0d241cf84fa09fc14482bd088607a445584e30166) (ReplayFast.packedGroup 6 0x110c053449d91562aba23bcb4515ce2baa215cc7917e229a465c842a8523161c1484431992629b20d6c4ad09ea06b219dc59d14a60cea1c9c15307250ede0108777178d0cde2758cfe8603331463c830b199a0c9466286ab169909b600a839f0aa905266628c0902910106020882882930aac6668ce302922dd2133c59d12cd00a602580290b2a29ca014ca7114d2012c18080290b3a16641648d05198a2fc41768ccd14de336c6718a6d0ad22dd432f82cd141630046c68ddb1a1e109417f88370a7a165473580431c363a2c24c8e5b0cc61e9c27787b708660b541c186171d062e345788df111c9060e70d868710f61e9c27787b7066d059e5368cdb0ad2060c5bd402994e2009c53483b7086210b402583d914da099c1368a6f02ce117c5218b0d05c617740498367075e00a43c085a882cf29a41db8301009610c439583d914da2df453781291c36165c2ca8d8d17e2197c6628425059a0bb450582ff199a292441b8cdb19c615a464a8e8b1812183435b89cd1386287c2c289d916f636544218166857737c415d4431876e39ac0258595060236345f8865f198a109416682ed14160bfc6828c01106e167424c8e8b199a396c5348a6f0cc604a470d8ddb0a7a29b466d856919c62dd468787a709de37c43de4425859a13b21f3c4eb062e0bac1b78344876f1664025439989462bbc25043939b2a23946d48af117de2fa41db437b8e5e1cac1ea436d896e31ca19bc43305aa37c43d4430180960dec2cc804b80960c34536417d884a0fea0bdc39f11b9012e013817b0096088c0b4816b1a3e29b207aca6f05161f7c1e087788097376c6628bf105da333432f82cd14162924276839114da15a466d8ce3004e05ec07a8c5703062dec3bf853d14de29a4343822314e22cd44c08983134e198c45a8df10f1e012c2ec88bb05c6192c31a87e31a0a2e2c0be894d0d260c020bece6b0932396c53786631bb6365c68488e506661edc6c683370c3e386c5f78af1079d012e1948a6d0a1a10b415780e90052012c1ba809119c20db2074ca6d055e13ac0df838f01d210c467f40f594d203d419b8e1b060239ac24c8e5b14da009c0bd8df114de29c43318ddb198a2fc41768ccd0cbe0b345058a4909da0e442b48cdb19c629a407a8c5703062dec3bf853d0f1e13bc3db8c8b18f20e5c45a86ab1b1a1a1c6878d950e2e23945788b8d034a2b346fd8de517de279c228861f178a34143ed86670cfa078c2ef84d504aa213c0be4337808629ba180c02702f6110c4e78a6d14e229a462b871709d617cc0df8a6f116a0abc6618a13066e11842648cd513d21bfa0bec825102103d60be83e702fa29b4013817b1be229bc53886631bb633145f882ed199a197c1668a0b149213b41c8856919b6338c62b818316f61dfc29e878f18f2302445a8e6b09321aac72d8c8b14d236346878d950e2e294c47283330f6e20cc6828b8b0c3e1d346f28dfb16de2e340d283930e7a0c044ad8527183a306c36c8707139a270c36e86db01ea0a2c5ab417d94da009c0bd8df114de29c43318ddb198a2fc41768ccd0cbe0b345058a4909da0e442b48cdb19c6315c0c18b7b0efe14f43c781bf14d20abc5098c79181239ac24c86ab1cb6322c70d8cc314ce13bc3db83990be6273c230817c873329b46f88e6b0ad2336c72d8d8d04460e646878d950b3e239430f8af10e9a0f3a0beca6f067205ec2218a690e2e132466a86ff0ac205f21ccc4eb14da0abc2218ac918262f6467f8065073110c6048839985ca285a19cc8b514e105ee536817b061b1444539427d8e2e1f943b88b7082fb0cdc19c848882f729bc6628bf105da333466d8ce314da15a41868b751a0a29543958b7b191629a40bd86ab0fb6273c2f982ef17ca1a8c2308c09072e276463c8c1d18362b2460982850da61ad40be817518e6001446f86150e921bac26680c282f729b46628bf105da333466d8ce30ad20c345ba81bf004e34145bd8c8b14d20c543558be5072e31e41578125050a13fc13e817502f630dc1648c09073227620c1cc8b03050e665648c1318e50c365378a6914e204a42998a6f004e33145f882ed199a197c1668a0b149213b41c8877f1b1a3654421830d0d0e386c53686ab14e23a2c72d8c8b0cc637c46ed878f1a1e13bc4728af108ee29a40138a71198a2fc41768ccd0cbe0b345058a4909da0e441cc8e1b0cc629b40e2854b1be236346ed8d0f11ca2bc472d877f1b2a210c186878f09de044400a84450fbe15b434387170d56336c7458c8b05923024565811918f210046f28bef0c3e326460e8c1b18261b4c21844779a0a0efc5e2861f17de379420044319a5628741298501024e00145ac43998a660e6453743b78f4e2b3427784f887330e64534812914e10e660138cc517e20bb4666865f059a282c5248d8d1b2a210c34383991a0a1aac5368c8b077e2f1430f8bef11b6009c6c68d9507321aac6628c8b17e20bb4666865f059a282c52484ed07221dfc421830d1d160eda094ca530e2e279c428895b10a604a452043bf97e20e5c1ae8c78876f386c24c8d950d0e29b4682835d18f20e5c6ed8bc50c3e2fbc6f286ba873329bc5348a71106629c46628bf105da333432f82cd1416292427683910efe14cc6c68ddb0a7a343c24c8e8b0cc61e9c70d8e5b1cd61d446f888e4871f29b415781bf003a))))) (q (q (q (ReplayFast.packedGroup 6 0x162409487510cc6239204ec12d0139058e14484768293024c432404d855e14640a78055030204e43c0804d100904a66ee8d0f070d047e7358e5b061e198c3e641139cd612643db81a482072f6c0b840f591760942053cbb50cdd027608f8c9080c700342af8a6c80b30e741cf8a2f04e100be52c811280531c844e68a4f0c1900360068a69005e00a441a82c8809f165468f404394e222d40a0813f16ee2a9c145848c801b00a4534802f14de20d40068a6d009e396c0218e1b1be229c43318bf10cbe331421284a31b1a341423f82cd1936300441b856919b616f463c830b199a338c5ba8d951086333c3c784ef1d16126473587b708660b541c186171d062e3457888e51a1e376a027c54b0b2a09b4229401189fe2de2006cbf10cbe331421284a31b1a341423f8a6f005220d474581350932396c166859d14e237c43318a6d19b6326c2b485bd180231e441b830b199a338c5ba8d951086333c3c7800d0022347c6ed8d0f11ca39ac19d400d94da06fc53886631be2167441a8e8b026a126472d8b87001a347c735833b11ca343c6ed4045826a28bc4ff8b4e805f00a4031802f008a117c2228443088e29bc52a8b65105e098453682b9027217241d585cf0f3e16e44fa4045805e00a427f81250c520a140a7803b14da0e3c0a58252805f00bc18f804e805f0114221812908be018c390860d13862734745844514d229bc63c802914e220cc70d804f02c600bc1ec802914e2198c2518d8d17e2197c6628425059a0c2c50582ff199a292441b8df119b6338c53681bf0ad2126453482b51812396c2e787ef154e28f451f81b3046e16146d0861d13e62dec61d83931bb5013e5348a6f00c60114221802914da04e4094845f088a0ad442083d90b9d0116534806314de04a401482b5094636345f8865f198a10941668c790616282c17f8ccd1812396c24c8135014e3a2c5388df11066198c70d8045062a24b44ff8da11cd629b466d8a4903b615a409c809119c620dc4f983bb1bb6070456e82a70ae214f4119878f02162ddc2778b7b17b618744728c1d18361d445788103052101165348a6f00c600a4251812914e220cc70d8663116a37c439087db18f2363453681bf008a26045218e6b00b2027412b8163009e0b8c23c802f0bba1f3c1c785b70126202c2488add085e109c27a84fb16890276534802914de018c2518129008a290c04e8d8d18f229c46f888b50cc620cc70d8e6b00b2260c4c08a6d0ad233145f8830b199a197c1668a0b1492336c0538e8b0932396c07a865f084a0b341858a0b05fe20dc6668ce31c363024609861d16f636544218ccf0f1e13bc3db843305aa0e0c30b8e83171a2bc44728d0f1bb503d61c785b70922140407a87a11a4e16e43b0895c81eb00a4537812914da04e40df8a71116a04d415a838f0b6e03d42b08623123e2a9c1d58bd30b1903d653480290946018c0948a6f071e16dc3ed8721008a290c3e78d8d18f237c453888330cc622d470d8e6b00b2122c093875305b1027653681bf026a16546248d1f141a024c12b88b880b32fc432f8cc5084a0b341858a0b05fe3334524883719b6338c0148a6d027206fc2b480a71d16126415a8c091cb629a41788ad705ca0bac6ed81490a7a1e3c27787b708660b541c186171d062e3457888e51a1e2dec30e8c130db203d44de4045894636345f8865f198a10941668c790616282c17f8ccd149220dc66d8ce3005229a4031812914de29b409c81bf0ad229c44198e1b0cc637c40538e8b09320ad46048e5b12e20164094806312e200a45378a6d027206fc53888b5056a0b941758149013a058c02289bd154e059204ec02914d2018c0948a6f14da04e40df80a7026a0ad412783ab07b2173a02cc491096212cc5cd89bd0c3a348402c898d16f6376c1ef83dd085a14f4088809c82cb14743ef414994da04e40df8135056a165467781db1a3e26f4517804482532954031c02900c616f4536406394de05945388663025239ac0318595094636346f88e1b005212644b58e8b17e2197c66284251a0a11fc1668c791416300441b8e5b1bb614f43c784ef0f6e10cc16a83830c2e3a0c5c68af111ca343c66d8148825300a44b58a6914de04a4538409d9b420e4a031c16514de128c6c68029026a259c031802912d629bc534812914e1018e70d8a710cc6376c0318df117e2197c66284251a0a11fc1668c791416300441b853d0f1e00a44b58e8b093239ac6048e5b085a36844f9809d085a36842178e5b17e2197c66284251a0a11fc1668a0b180220dc29e878f09de00a44b3816312d63a2c09a854b039611141e285430caa14fc66c856304fe0a240a48ad51b2a343c6d488e517de2bc46f28400813b1d4408588e51a2e0c02031c09d00c627fa04ec0291be229c43318bf10cbe33142128d0508fe0b3463c8a0b180220dc29e878f1c36259c0b1896b1d1604d424c8e6b1812396c32283c50ea20fdc4728a2f105e343c04e8149060233645648c13027216dc0ce84a682cb29bc5f8865f198a10942518d8d1a0a11fc1668c791416300441b80291cb6099c0b28e8b14e237c433184991bb614f43c784bb1cd60cec4728d0f19b60522031c029056a1914031819a87ef00a415a83f70337066c06f44bb80521674133815f02c6152c0e58445078a150c53644b78fde0612251c5330052) (q (ReplayFast.packedGroup 6 0x376c53689e70e2e336c5398a2d116a29a42f48b5118a608446f8861511ca186c5788307079d038612882e300021b142b9843b142e02440d2406b9d160a9c70d8df100d502ce275831d0b32279c38b8a2d116a29a449e8975058210fc3b380b3000209b450b83e10d910256373882501d5020653487e7129a2a8c4ac889d14ed01a66828bf10cbe29bc538804d18f20c2c1738b5b180201043b58a690fce336c5368a73116a101407a84991cb628b431f86631cd620d47458069181237c4070812b0f3a0b0420d891f1c3628fc51e84371b1a01ac5628717012a33f41928c1d18361b6404086dd0db60a2c46b80fb12421a3c1e140959a0a2fc432f830b16b630046d089f305ce1dac5368a7114de198c735819d1b2a1e3c6d484ef0f6e10cc16a83830c2e3a0c5c68af111ca112c04a8bee81c329a45388a7314de22d4516840500d230247458d0517e2197c63c830b05ce2d6c600876b0932396c7358ddb0a7a1c5c4f38643054e0b8c70d85e916a2042c6298211115d02560df81b280d736845f883970662338c67d819d09061e3c6ca8da909de046c3db843305aa0e0c30b8e83171a2bc447288db1a062fba034c27114e501066828a6f14e22fc432f804d18f20c2c5ad8c0105ce336c5368a73116a03d424c8e5b145a29a431f86631cd6084c6c688371bb614f41488c090d560104645839719fa3654421806917da1e7422f841b123e28fc51e82851566020430d8d0b030601ac745406980d2386c6828a6f14e22fc432f804d18f20c2c5ad8c0101ea29cc45a840514da084c6c68ddb05221aac0208c8b072e33f46ca88430e2e302417388370a7a1a1c66d84991cb628b4534863f0cc639ac2dc806b1d16190c08182e30c3e17a45e6861b18a6307436c86830785020638b87e7183a306c33086dd0db6235c174406b94e210b418a8a6d14e629a445a859909d6088c5e587ad131a03a2034ca7114de01345398a6d04260a44157842d062a29cc53888b514d225d438b8a6d080a28b442982a709ae0b8c28684eb088607342b9898d168e02545924041852229cc5388a6f14da013410982af085a28b445a81390a320204125806b17da1e7422f891f00d2247444880fd095e1044020406b94e229bc3318d0517e2197c0268c7906160b9c5ad8c0114e603d453682131b1a20dc6ed853d1be21e3c41a8055046e22d420282910e2e1aac60482af085a126472d8a2d14d218fc735806b14de29c441a8a73116a101438b82a714d101ae70d84ef0f6e01ac6878cfd064a307436c80e10b72190c14582e3078617a43418bcc854f22d4321898105810a465378a71009a29cc07a8213085a0c5453487e7116a18fc148859909d6088c5e584670f5a17d41a0837501d10a4653988b5080a29a4138c71704830e943df8642842729a4516863f116a25344e785f3144e084c48a406b8932396c73588351d1637c4489404d94de29c45368a73116a101407a8a691a0a2fc432f84ff009a0a4422f89810582386c1208ca91d16376c1538261074a302403585bd14d901ae64582ed00ce0b9c600806b14da05641ea406b822a01ac18d82e50b4609c215bcac30df50a9e6ed8a6f14d229cc07a8a71009a0a446548e8b116a10144c082c11c36117c27f8d0517e2197c17182b718120a9c2de8a6c854f322c176806705ce3004153806b8932396c735876b00d50ade5388a7314d21efc148424193ce29c45378a73116a0a44536883f048229a44a6845f0b320c740ad80b319c909061bd825b1369046e4f984e91b2a1e3c120811a852329bc5388a6d14e622d42028bed19520dec32142858f3a0b2c4798b9c809b29cc142898108be29bc5388a6d006a03d462b8e8b062a13fc45a84050932396c5168a690cc634147358bf10cbe0a44604804d19160bb403382e718020adc130879d022a247c6f882e51bb62acc1608e1b0592279c45a883f04b60dec4da42c99b1a20dc29e878f09de1edc21982d50706185c7418b8d15e223941388d0e856f34145f88a6f14e229b407a828508be0a4402682ed1916019c600865f05ce30244f38a731302315c74584ff116a101424c8e5b14d2198c73582e3056e16e44da810d1c36376c12d8df11b1a20dc29e878f09de1edc21982d50706185c7418b8d15e223941538d0e84e32fc4355849119fa12c413842c1927a256c428887312610a9e5f88a69161a1aac67e85c7183a2b2460986830b6e1eb4248410d92b60432148ca7114e60a143df8a68850b29cc5388a6f14da22d45f68c57080a0dec32140f594de03d4534863f14e229cc45a87e70dfa1f743ff8937139228fc51e819b0f361c5c30885bb0e8a0f0424d89471181066e3f3819a81eb29cc5388a6f116a1ffc3ce8405195216e4539897713921732075c3a501e901a609c8055065e01a407542719736171a136cae5068a314c1ca8c3084d3186c1344267881a190a0c0c6610a020ba2085c10b0d5633f2020c4b3062a10b40c083a7010201042db425b94d221ac4ed423f8ee21dd4354423391862fb20dbc2c105d905c63ba8a730f621bf4516863f02e20bcc20d8a4714a206dc11f880c84530c5c27941a594da06fc11481eb158106766d0825a83371c8c570417194e625dc3d8880e82cb110c244412d94e61e6452a8a6914de28b431f85eb197e22d4362890305c6290c47986328253) (ReplayFast.packedGroup 6 0x1aac645806718f20e5c68c80270e5629bc0268d8d13e629a43808c09145a22d46ed819507221dac29e80551066386c3eb8663055e2b2c0d98df117b61e3c4728af1074603a464385bb0fb2066c4bb881d059e02040d140e98d5631e466d8a6d001a2fc422280e906c236546d48bef1bca100474581e909d6013c1918d2a81d300342228a6903021b8a04bc00d14da025c38e8118812f025c53780350fb2009c51c872b14d21f5c0068a6d0ada03a407a88b514aa264c4bb88751a5a27144df82af10aa0b3c12889530c661f3c47987f101d616d207ac035004e01540068a6d01ea116c15782d701220e7c11d81f1075d03d602a800d14da0f341cf839d04f103a604b8035004e29bc3ec89e7001a29b42b687990f2a1e5c60f85b904ae181c69687c3163604ec11381f308ba201c1e281f10a99025e5998a6c80ab1654006404b94de272451c8068806b29b400681d714d2003418a8a6d006a04e428c805514de012c2228657095e15b444882bf08160ae40ed8833145e346c2e5819f012e1042025c595001900d62168315006a29a43ed8a6f001a29b42b6871301d203d402584450c7e0abc0eb81c7076618e403486e912f614044e689c3139e31dc07d8a69190a14e429b83e315c903ee5d8855f088a29b42b687010a562d1c4c6840e81eb00345348a6d01d200d464381d7062a10b453781c70fb616ec2228a6f0f6618e43be40e98b2a003201ac0e9001a29b401a81d717f2347a074c595001b29cc0068a5514e603a40318a6f14e2003445a89770ffe1e7c3d089c90b722442074c00d14e629c46358a5514de04b445a8cbf112a303453487d70f321cac52a8a430f9e1fc451f8a6f116a28b431f80e914d21f5c3cc872b14aa290c3e787f1147e29bc45a8a2d182e18fc27f8125099a279c58682e30c6623cc334877b163a251c4a782f111ae29fc24d85a3092212d4385893f071e094a074c9e7161a0b8c319862d11e61dec3748947129e235c53f849b05d22f5412a8211042a1c2a070c8ed11de2222020ca2114e500365388e6b14e62fc432f8a691a0a01042ce800d1b4203846628063004e0b3415a80e91d16291c5298e1b048a37c463c830b092a282c6668c010ed629bc33188b51452339c5098a6d19b6005c2b48ce316ea06743c78ddb103a34a44728af10746148c6fd8de519ea2e2c07a8ac50a6616ec5f28d8d0c2a36541928da918122fbc021cd21008503d65368569171629a445a8a29103a336c63c8bf1072e10ac5e28c09193a327c3c687910f121e4c3be848d01d7251c22c40e992d6009a070ca7301d20034020859d14de29c453682af039a09dc4fd8d0517e2197c0708c7906160b9c5ad8c010ed6294c70d871714a2291c45a8663093229a43f38da11cd6005c3d281eb083e2b746c68df1012627cc5cc890d121208fc5b98cbd0e8a30ec72d899f0f1e3a2c3a888e519e103a66828bf101c231e4185865f14de29c45ad8c01001a36845398717009a36344f982e70ed6376c29e8a6900822cd40758e5b145a22d4536891f0d8e0abc5298e1b0d5612642ce8e6b01d206fc0d98c8b04ee2f6c1cb81eb04fe07dc14481fd19fa2b741138df1012204dc09489ff1d16228422182bd093903ae38b86fd197a1dc40b840e994da0ad40df827703d631f2070c0410b3a0d745364095874a16e404a406994de18fc1748bd5078500360208a7300d2294c24c800d1cb629b42ce8d0514e239ac5f8865f14d206fc5378663116a18fc51682af18460d74361840712922c7413b8ddb18f21c643d686ad03ee07f41858b5b05ce37c460080e1009a322c6c68397106e33f429e8d0f0f1e239419d8e8b09d6059200bc017071d01a65368a73008216745388a6914a60c546118bb1055e25244688a6f145220743b38069008216741ae8a6c81c329b40df8519055a04e45b4853f0496058c0c784f5095a0dcc36840b3862a101c0be4081939222d4514881d0c7e1f9c37e871714c21d140b9868511f22a4440c879b03c901a638b88df197a1be43be81bf00d101ae50b822280d3284c3da4041808201a40138a7300c625dc4e4806b14da339c2cc88e080d71c5c306406994de29cc0208063145229c445a897714da01a4157842d19ce0c54534859916662b0438b8bcb053e20744e48a8c80d3272438b860c809b29a43f38a2d116a25344a2854f04b62f52020c0f50932396c5398a6f145a29c445a86631a0a39ac5f8865f14d210145368cdb009a31e41858b5b05ce30040208da10ed601a464586ab072e2f9c67e8ce3033a120c035812b074a2fb43ce82c11812106c70d8a3f147a02046c68d951b52376c47d80e10e2e29a43f3863f063a13ac4ce80fb17aa0ba405983c281c33a2c081811f198e09a2059c3c1128e0adc24d85f50e81020638b8a690fce28b431f88b50b1625344e787310dd101ae0208069009a1c5c6458a6f14e229b46828bf10cbe31e418582e716b630043b58cdb14e622d420280f50932396c3318e6b14d216e40408d8d012a30240358a6914e629c453788b5080a013402080690b72025460486ab17e231e41858d0519160e5c67e80f514da02046c68d950cbe2d6c6008cdb17ce338c1578da1145a16642218ddb11f602cc0708e6b0932396c53886631a0a2fc432f8c7906162d6c60082e70ed61aac1cb8cfd033a1e9c70d84ef0f6e))) (q (ReplayFast.packedGroup 6 0x6760bb89f5140200940498b99078231dc563416d94e20f040558a0105c6222c5cc81a90c5d00962098a6d055e15b40b6832b179e0f1c0128033014a155a0bbc99b14d90366328899a80d301a41868a6c80d329c407e8a6d009e01244f38717082601a453780ab02ee0c8442a85e107f604a415780d90a6a04ec56f8aed091a1ac43578a0113fa28c41334177809e29b4067899a80d3182453889e70e2e2144034888d05be31840bb8983131207d40f98a6e83332e340cc40fd9be229c45398049009e14cc1268d8d1cd6368463c82c319561aac6458a6d19b6019c0ce8e1b14de376c51688b50cc608d46048bf5030234640ab89f313aa08ec72d849909de1edc07e8311070604345c68af111ca079c5ed8d05098a1e64135891f168108ee5398a6d0ca2266a11aca7114de29cc45a8a6d1336083e1228a72819f033c4fa419d809231e41618cab1916019c66d8a6d1be229c45398533049a104c6c689e71b421c5c35588510a16294c16f89b5187a396c4c089830a02063c604898f17ea34640ab8a6f1bb628b4331804513aa2fcc0d2836112560674199814716de37ec3c1812d14ca341412e8234831f29cc52989e70e2e21444da89cd05be260c4c08a7112b6231c304888d0012262403484e512620c24110879d008101a652989e70e2e21444da89cd05be260c4c08d0714e2256c463820f0c122234004898904aa139424089310c921b3451e8220809f01a40b58169009e29b2034ca73049a37c453884db09ba39ac02489e71b4231e41618cab0e2e1aac6458a6d19b6019c5378ddb145a22d4331818f1b1a08ec70d81b505b6263c12587990faa29546358cbf181a26b448f84051cb626044ce8237098a1e144ea84ef019e30245fa8d1913e62f6c4728af1171a044c5668dfb0f0624ac1b08bf31486076404b8069102e23dc34e84851111092e5de8a6c848b1e6452a8a5f0f5e303211fc79b135908ee5388a7309c21c5c53684d3031e29bc45a8a2d0826136c26e885112b6294c0268405177a1e6412e87d5192a31bc4198895123e260411b8a8b0d4e24c43af803f1266248211bc4b30a59063e53788b5145a289c2cc89e7164606d416d888f10c2217c0c78a76846b29bc140890d0c7a174c5ce82f1083a301a119c69d0d4d07f601e850503f908962c9806a843f182c2ab4215850e33bc59e8d2b0006006c01c8c7f07820ee458e42138ada11145598bc103350846151806c802b005417289508403275468781fb89de23940fd41fd98fe08042d041fb95e2051e7358499028d0576396867b02b907de529896283e719dc12841f198fe34aa0f5c42309f616042a341e58ee611f20edc321188d060e4e789850305071e2808c46838b336c536818119f5060e0c18a6e835b229c5f982ec834b30244c7855c8347236455e419f8dee2d220cecddb1a1e24ac6ed8a6f11ca15443c381d0831f17c43b988d3031d066e5598b24832b140c64b418f8be21d0a0c1c93919f104b63c1812d02bd06064bf8c8b18f21aac5fa8bdc82fb22ac64b4157906e1aac68c4117889a055c08b417b9b42120c07441738b72113a099c783026632ba005c2d10015046e091801d003216dc08d41718ade33ec56d830282670504690813282c723940b1416581260d9a074cda101d203ac61c892a82c713bc578814682c308cc539415f99a21cca0a3cb8d0d9e051a080cda10201051e07e810d11a904b60a08147044904a63cd8a07141a213c4d8411f8f0630e439941038ff6087a07dc0fb02060c4208dc019003a0eda08cc5150562092a086ce831161042e6cb884282073a2c34a40fd9d1610ca07dce8b0e9d03d629e858881d730ec3c740e98f161e3a040c903056d018e1f385b280b3074c5fc400992d20022026c9cd0eb5004e009823a80970e443b5404590a20b0408688c4806b29bc38b88530c86058412881fb1549009e284838b03590036538800d0b2a29b41868a6914de29b401a800d03ae01141ae8063055e09dc14f85bb08e61c643da88b51452142c3be89491846009c0ed805902be27fc5e84045801a1654536830d008a29b4006803503ae1c5c5348a6f06ba1f9c15788b5145a10b418a8277179607f40fb897b009601a4280844509110116536830d1bb600d46828bf10cbe29a45378a6d001a075c1ae89050eae282c60082e70ed614f46d086ab0e2e15b40d9863f0cc60abc45a804d1b1a09dc4f981eb184a2f6c50c8add02761e9c64580931be20efc4728cfd1b2a36a45f78de51bf62dbc1d180e90fb2066c393879b01020112074c2af001a075c13b81f703fa15b4534844511fe05ec74584011c36294c4ba8986808b16bc128403594e200342ca800d088a00d40228a6f14da00342b6806314d220cc0e2813918060ae450c8235061a194415e831d1142139c4b74097876201564a98c0e808b29b400681d7001a00d453682b9143229a4537863f0fae011451c87d900aa29a40068a6d006a0ae450c8045012e29bc51c863f0fae1e6437e83b4812f04e40ed8b65100e07ca02ac19b0dfa21241da404580aa00342ca8a6914de29b401a82b9001a28643eb8a2d0c7e1e641da8127088a04e42b6806d03b62d042a588ff143a0e7402240558abe29b201aca6d001a075c02a8035004e29b404b87990619025e536855f001a29b42b68b41006a36845f882ed012e) (q (ReplayFast.packedGroup 6 0xe9c676837106e60ba4280833d03d6046453780ab0ada25d454c86a710ae21a447883af0a8a22ac037404f80d60ffc1e3870106a21a9c12e86de802b29c45368035002a29bc33180ab145a376c6f8824d082636342b681d71cd6003c37b80490ede0a2c38b8da113ce0abc66585bb05d21d1c72d85010932013c38b800f14da00d40eb89e7055e332c174850114e200545378a5310a20b7c4c08983008a01b41f8811080db1c5c209828b0e8e00fc14386a6809f386c0598bcf026e01b41158b770f0a275427787b7019a16ec24c8e5b13ce368463c82c31956322c0338cdb14da1dbc14587170d5617a40278bf305c20e5c1758d19021227cc5ed88e515e22e3408680fb1d0224645668dfb0f0624ac67e8361039e3412066c129050e0bf41da40b3807e29b402482af14de28b4209828b10520cf402782f1016618dc2d88287046502ce37682e3104a213c3864015882629b401a856d03ae003c024876f05161c5c00a831d055e332c3a3803f0b2220a4589804f0dda098450b8b08809f279c5a886070ba22e8c3b4403594de003c3b7871714e202cc1498955006a1fa43f0804f116a28b430c887110da0bf446488ea809f012400780b318da1dbc53687170526156c5378a71116a28b4145804f0a6227b40b581cd11fa247c32c84570276086c0cb8579043d013e007876f006a17b44aa87e10fd222d45168aa3009e1e6c376804108360cb451f88ed11de11b2059c0b3062a29bc53888b5009229b4007876f05161c5c0668501188e3304676820f194e0acc5d240cd862a104c37b876f05161c5c0cf82e905b200fc14f816f105102ce1268d8d14de29c43318df1009231e41618cab1916019c536800f028a1c5c3558da113ce0abc6ed80b3019a02cc4f3871714da0abc5378a71116a294c428895b05be10146838981194e1e6444a8c9515161d7c5db40cd9c3603344e48e5b194e078c6048bf51a32055c4f989d509de01a457888e517b6005c5b940cd8e2e003c53682af05d21f5465340b394da0abc5378a71116a0334537831d001e29b427580b3133a03fc5de40cd830e03344cf899d099e092a066c31d0826003c38b819f05d200fc66580cd03aa074c0b584d3019f093c04d833c8167104c37b876f05161c5c0cf82e905b200fc14f86a6806b273c1824025942e2daa007c0250826003c19085cb10a2003e536830d006a003c299403594da0c3401a8a6d0ada00940078717088a023467680b3009229c453680250e2e003c01a856d03ae29bc222808d19da00240f5807d062a104c08c8a53153221a40678981130605244c481f313d617943968603093e139401f89c3079220a414d89e08293257c22281eb062a104c08c87171302260c500898903e61cb42fc803f078220a417d837102f9033e38b89e705bd02ce067806b862a104c1fd83fd016611140f58a6d03ae046443488ab15260f141a98a04806b00d40128cb0806b29c4539807d001e1c5c5298035139e193c63185771306277c4f2815d029100d65398717001e294c0b48ddb1be229c453786631b1a29cc126804918f20b0c6558c8b00ce294c3f78cbf1a0a300441b89d5145a29b4012807d0ae6260448f879d080a1c5c00781f71cb6336c355806b006a08f45f9839719fa200468e88e5066601a45b78dfb02be2e2c0d28309091905a60b489e7187905a6538802514e601f45298a6f080a003c5368ab300d5057653982a114a61e6454580410ebe0f2c3e58a7e8293266c536408d95660c54309819b198227ac6058c4680d70c542098a530e2e279c4ad8ca105be14044c08c4719820a04676860903e6262439685e7112e0dda031c31514da2acc48e8cc1095e0842026c2831791005620981d70a1a0ca400a8213044a088c1cf8313011a285a007ca6d004a01340078a6d009a11542b681d714e229bc1d9818314da009420981d70652088c309816902d601ac5d4400f88aa15b428681b506d20d8c00784a1026e33da026ca71004a29cc0318149004a29cc03e81cd06520124221853114de28b448f81831566184c6608413009a33b20a4c15d065206d40c3836906a6003c47e809b09d60eb2031ca71004a32c45398a6f145a009403e850d065201244ad81830826110c111861300d6013467680630b6e04c461a80a306ca05220aec9cf130a29dc20c8cc2809b29cc22184eb14de294c202895b145a279c28687170c1213940268981131207cc0ae85f906ee0bc41e0882302d9013653980090c1201345298a2d13ce11c403b86e1138628f422c819b07920a042f285f706f226220b6cabd0df501ae11183e906c60c4c61a88e300d500960128a6d177103f616d895b036903661e0841313ce1c5c0268a8b0ebe24c44998921007e02040d18828819b0a7c3ea827480d339ac72d84990331013e5398855109e08fa012ca6d061a03f453681d700d20abc538856d009e01244f387170a6629bc06c8445033a0c8442888550bc204a4295817714aa00940018ac715be1f1c09d85db1462194c11382e316722f62012ca5504ba104c1fd82db088a29bc0558a2d14e229b44f383c102da20ec0128093011e0334261808b0c4e2fac12a419d809e03f403480490e2e279c5378a71015614cc24f8a33138627340ce8717009e279c07e8a6d14de0364519844514e202ac5168a5305be26044c180450429) (ReplayFast.packedGroup 6 0x1d4065404182c2190a00bc01514da0124001859d0b32165453989e70afe016427f828d082629bc01e810f145a09346c68c8b14e222d4202801714de000c2ce859514e629c445a84050cc637c400a8a6d009216644f3857f00b2396c27f8da1051a104c01e810f145a09346c68c8b041e02546ed8d0517e614141768067180220dc4f989d5008a0fd4020818e808b386c277814715e223945ed8b7313a20bc45ff401798120abc4bf8067008a386c6ed80171a0a1e6465f8c17181a07f44c088b514862c34171805504c223cc4ff8080802f29cc53888b50cc637c472d8a6d1b42300441b89f313aa13bc0a38af111ca2f6c0a08d21002e06fc2d48b7303662b7448687ef128101164f3803d08260fbc1fa885115fe0cfc052808115a20e545c4825280830a2c353401594e23634001859514e60934537859d0092322c63c82c30d561bbc033804118122fd468c883714da0abc4c78015194a33b46f888b5080a336c3318a2d0b32279c2bf8e5b009e0124001859d0b32165453989e70afe396c6c6824d14de322c63c82c30d561bbc033804118122fd468c8837131e00545368ced1be21a1c45a840519b6198c38b8851032630f404689810fde01145258bf31a0a0d8430d880119a203ac68988e50666051c5b78dfb0f06376a027ce1b1bb62754277814715e2239468781c506c234145f98799182e3034521891f13022c340cd816500a9010653780151b1a000c2ca8a73049a01246458c7905861aac377859d00ce22d41078d05180220dc6f884050cc61c5c2cc89e70afe396c0208ddb13aa013c4e689e70e2e1824272859514e600244e186410b3a22d42028851032626044c481f30bca1cb41e48735147a2e943588b98809f386c277814715e223946878cfd072e09045f9404192ca279c45a8717178626d444088550b720df43cd864b0cb6226c46f86af174900566ed8049000616742cc859514e6279c2bf8e5b1b42322c63c82c30d561bbc537806719b629b445a8663049a36346f8804f1812263c5fa81811a32055c4f989d5002a27344e180410092000c2ce85950b3229bc6ed8d8d1b42322c63c82c30d561bbc033804f18122fd468c89f31be2198c539824d02ae275400a850114da0abc4c789e70afe396c45a840519b628b41f783f512b6214457f8193130201145f981a506c224ac69488e50666051c5b78dfb0f0604b409f8b771a0a0a2c3cc8c950faa225406c40419c3613bc0a38af111ca34a45ed81e706c20e146828bf30f32292c6068a430ebe116200acdf114e6279c2bf8e5b116a10143318717145a32845e189b51c3621542dc84ef0f36051c35c804115e228fc00a8978809f37c46ed8049000616742cc859514e6279c2bf8e5b1b4229bc45a8405191631e416186ab0dde019c331824d1b1a02541078bf31a0a0e5c6008cfd02ae24ac0bd8d2911ca0ccc0a38af116de386c6fd818f0f06051400b8b72802b36dc09f801510f221dc1458a650782191c21e40159b6a0e1426288ad07a20ba2007c9d517b607ea001ca6d001e0a340018015073a0e7c614403586b20d7c253401594da0444001c003051629cc00a800f14e201f401a8a6d19da018c0278a7100c2000c1458035002a29b46768ca504a629cc03e8a6f182e1e044f5800f00c6315c4234063882600f418a8ba080c329b44cd403594e629c403e8063082629cc0018a71002a01f4536806b00da00d4007828d0ab60a2c03083fc80db29bc4ed83a50cca2054376406182aa0a3401e8b2f0a0a01841d38ab10136304201aca6f14e6294c01a8405058d01ae536800f17be0a3443388fd04ee0aba001c00314e629c403e883f06420054007828d082600f427f8cb114de2ff44928a2d1755018e1078a6e809f2174537828d082600f442f86748007000c536403594de24e45398a2d0b4a260440a807711de328a001ca7114e600d45378a2d002a1bd4007828d082600f408789030782000c0278a7314de28b400a86f5001e0a34209803d021e2084658404f9962003c27f828d082600f4537810f14e628b400a83150dea294c1e9840505e221ac40a8c57068e1734163836f08be33b460a403594da003c01e841314e60054146804f00c61cac52a806b11a229bc2678a4b08be00d43f782290a0a0232035ca730f321cac00a8315001e00f4209828d07fa100c5388c2d00fa141441486130b6e29bc1a4834f182e325a031c00f10ce316a027c015062a003c539828d009e1cac52a87f719da26941f688d110ce29bc08384cf1496056c22f87ef0119013e159800f17be220c43388fc802b29b40078015009e0e741cf828d1851013e00a811114d9005653681bf002a29c201aca550f32290c5b140158e2e279c0078a7314da0a344f68a5509fe1acc0aa815b002a00f4209815b14e6012464a8a5514da0abc4f3828d04c202445378a2d116a043c44a8cbf18321fbc1d58b5110aa181c1d48085032e03843b181f9082a1ba411082f1129e030200acc2713fe219c172883f08720d1c25f8983113e21ac4378b51186611bc3268b16801f29b4186803514da003c00a8717052631b4581401594da0abc00a831514da00d4209856d03ae003c145871719960ba43a38501007e11140f58829188e0dcc1b883a700c633b409b804f14da0054007828b08261c5c01a81d719961d1c01f83151052)))) (q (q (ReplayFast.packedGroup 6 0xc0fb80d1088613ac640885114b200345378833050e256c04d89310fa201aa068ca59013602cc428895b126224ec49987211a0e03444f18149187a05cc06d84b10159034652c875f14fd02ce0ad81610d71000e52c809b00061ae405940038ac2000a059ca6d0fde0342001c00d00060a1c53680b31695055e4288a590136003406b8ab51776117c53681f30b6e094c5bc80ad09d612fa06dca59001a0a1c31181d701ae06fc03840d7801a036c20980d714dd036e143800c81af20cc20e40d581ae035406d40ff82ae19ac07f8a72817f143405f40c7818e29a20edc1db001902b64e480ac80eb01d453440a1814229c20fec56d123e29ca077c0ef14d1022638b808881d315fc539406b80d629a2027c04f01d101360df804c83f715b43708a728063161c01841f998ea2cda0fbc0cb174d005e00b810083eb075c67941f383ae26da0f8c1d70c6107be0df8a6c83db075c66282cd05a224d4645402b998a00aa0f5c83f139e05ca0eecb9700e1076e0758c9683af000c00641d580060032050c0a114e501be0378a7283a712e45394015802a29ca0e7c1ff14e5040e0818a7283970ce453941c98a1629ca004c00914e507161778a72837b19e453941bb9a4629ca0dbc25914e506d61178a72836710e453941a98ca229ca0d3c4d914e506963f18a7283472f0c539419f8e3629ca07cc0f914e506766318a72833331645394197848e29ca0c9c51314e5063e5518a72831b177c5394189961629ca0c3c7af14e5060e5088a72830327d4539417d946629ca0bdca0314e505de5218a7282e7127c539416f8a6629ca0b6c23914e505a62bb8a7282cb1524539416388b229ca0b0ca3d14e505764c08a7282b7287c5394157919e29ca0a4ca3f14e505163d08a72827722f4539413792ee29ca096c98314e504a63cf8a7282231e0c084c10914e1043e0548da11be227cc569800e821b0e045df41099be2198c5f040bf801a27ac05f8b390d36076a063c413018d041e38b882a81ff1e8431640f1968a1a2a076cb550af9025e59d809681d7000c67985b681a306fc5a0406794da019c3e48bbc80ff11e4539406794de008c5368bbd0d0219fc494892f0b060a1c14e807f082603ac5368bbd0ce603bc22187ef15ea1894076806701e603c42a982eb0a0608dc129407f8826008c5368bbd0ce603bc340867f088624a4497892700fe2a7c537858301da034419b40fb8962041406340ef81de2a0207bc74b073503b6339841315ea025a075c0eb125e24a433f868100462ba453940eb977a29b204bcc7f0fbe025a06ec125053232d42d480c481b7037406d82a881c303dc2db40d9839a2d02068c56116210336604898f036d032e5298a72818b1a2c1018561039a1ae2052c9e715f901de4f980768067104c12789ff00660292060c189031a129a059c1bf14d902b62808b78815718342db850113920bac24840a98a321e0202fc501139e017a050c8b50919026e4638a72812f13ac6404095850e1082045c7190e2609ca044c84b1061020e42288990411020646f8b7080eb00f44048ab080bf0c54623402380460032018c417185d00be4a68624804729b40118595022100ae2b7807480471114143859500462c0c5364023804600ac1ce839f00060a1c2a58081005e2822011c02b004616540594023873a0e7c04a8a170b2a279c2098ab10e3229c4537800303960a1c2958533040a02240938083078a27fc644825700460fec42d80cb0b82034400280a507ae284c28084c70e8a28345218ce905c500ae0e5802b14da15b45a0402b850e165402f839d073e025450b802b13ce27fc041831f0642000c03f84130e3229c453783a103960a1c2ca8265006214ac52a8651093e27d41038d07143a14044e68a0d13f2297401c841d05e20b4c509868d082a31dc3e74031812a0994018405f960629b2018c39f073a29b42b6853b03de317a015c54b073a0e7c04a8a170b2a026c1eb89e700560c6429d8a6c80570e741cf8095145e285c2ca8003050e072c209807f01360f5c055842d13ce109c21780870e3229c453781eb016614bc64a8533014203bc20e8bbf00560e2c02f85d116a2025c280808b05e229b41c0820b006208ac23d8a7d02760a6c54184bd11ae251c2ea409794aa131c5e18983141a00546158096814316541ce839f012a28bc558809b07ae0a1c50b841300fe02ac21680b303d610bc1f48253143a34ac2db82eb010607b427a83c500460a1c29785330686028405484ab0852147c0568521006206f40dd40b3861a29b2055c71914e229bc1fd8a5914da152c29d850b194220cc28081f081370abc53640958b2a2ee4536407d94da15a466d8cc5064e0b3464d807c811b29cc5148173089e1e8446189ac810b000c0064081839229ec127407d855626ca00ec021003a069c12140779bb6003a03accc50d560772037ca550ffd01b618588a700063312035c07f01da0312033cb3b066d01860a98b9f17b5013e34380ea80932c345f9404593aa058a020c087010100c61528a6a802f2f8c3438782802b1ebc3d540038006165453985990a66000c2ca8a7314de005445a8a70802b1c5c5368a6f000616742ca8405002e0c5400a803d051a29bc20980030b2a163c2c385990b3a010427f845f17fa0cfc172837506ae0d341aa80590062325c12781050b6e) (q (ReplayFast.packedGroup 6 0x20ba09ec00d0ab213ec018412b827a04ac0ae864281b70e5c06d416f9882229c4bf83351811055e006859918a9045e2868443022e04c425989568267003414b891704a60a2c0e882ba823f15646174067875e024c3654003801a000c0338156803f007c00d82eb066d045e00685c90b8601e408b824e8217047c0858061014d005e6628133002d0076011801c82db008c00e40138046004a008c02300210116011804481ff008c07f406b804601aa0b4c0230339000e011800282cb008c0c74163804631d2065c023019504b6011812c82bb008c0ae415b804606ca0a7c02302dd03a601180e8811b008c04640c58046031206ec02301b901be011806e829b008c0e9400f8046003a0a5c023040100560118014828f008c0a34069804601a20a2c023039d044e01181128277008c0e540098046002209bc023038904d601181b6825f008c0da4129804606a207cc02301f104860118b0e8223008c0cc410f8046064a081c023031103be011818681db008c0be40e3804605ea059c0230ffd02be011816880ff008c03f40ab8046058a054c023034102860118144813f008c571409d804604ea03ec023026d01ee0118af280ef008c094406d94de376c6878032807f0444537403b998a29b466d856901b500de6328a68806b2a1c2d44033830229c2014c05101bd009e0df815a803b29c4009c16f14da065401385b70352004c22f8033006a0b1400e4013801a06a463a8971032a009c2db8029001a1c8403c81c3002500a609a83eb105e2e5412740279be20214662800d0352004463c82c3059a29bc331815718ea34845368569005200345368d211be206a40088c790586021466282cd09da396c537866302ae31d470d845f004e02746048ca500fa3684025816f1b1a27cc0078dda8053200c6c6861319b6326c0a88da10f0a00ec014819f006d00a6690800d1b1a05443098da10f0a396c0428e1b181201f44f9800f1bb5009e0818965010a331400681a9002231e416182cd1936336c53681390ad2009c6908df114de2b8c331872118ea00dc09681290c1a25c401488030166173c5dd89c31b1a184c3f781511b421e1401d82ad03de252c38a818500621fcc049864114fe1c141478827168a145c0b2403b82ae003463a88030c2636846c68d210352396c70d8bf300da310403b40378e4231d401b812b02ba190a01bca6f15c600dc24b86350c96069201bc00d082603ba009c261027231d41568013075607e4321401d807e00346c6815114de2b8c0ca8033006e0074604807b0a4a29b40498b7305721e1401d8123038207340de401d807e00cc6f884a9001a36340a88a6f0cc6004463c80851cb631d40ab8e1b14da01f42b88567106e27cc01d8123003a1f7c2ac8ddb15aa003a01fc13914d900d60ca85b7006600dc5378ae3002231d40068da1013e094c145812f094e00d4413834d007e36845378ae30e42065c0f589cf13c6277444280a105f500fe20987df1052188c28e803f039a05143e4819504a604bc0ab800d172207e42dc82b502da221c21840a19216241c076409f9b4202a4536403b810a33140088c79013a37c463a81950e42094c055815d16ee29bc331801118f2021472d81571c36376c00789f300760c2c1558bf318121f6c0bb84510319027616182cd193500ee6628a6d19b615a44d94033810a33140088c7905860b343908e5b18ea055c70d8195001a27ac28c81eb1b4236340a8803317e60c2c5058a6d19b615a44538c41106e27cc01d81571572145c72d84991cd631d470d81230fbe00742a9855915aa376c5ed804480772ddc129810f1bb500ce006872113d607ac2098ab90a2e31d453787db0076140456b84fb12e2068c0d3851b025a05dc42a85b9030601fc3e780af0566024c04e8561155e049c67580330685027625b841a80771c8455c85170a1231d40ca8a6f16f2094c145812316c200742b085530ab22e5c01d81ef0cce29b41568aa70b5a29c405081fb0c4617fc0a281ba8077145c2848195001a298c21380e3178e29b2019ca6d037e1af2008c03b032a00cc2db845f14da052c0088252806f1fbc58a84a88067003401b803b025a0654006816f09fe104c0198261101206842dc81d8807704940068299013a31d4390860d0a02053c01d409d801a065401e81250b6e027c04e8a6c813f003463a880308261c843068501032a29bc2db8253090e0bac2b088b3013627ac53681fb0272027a019c03d10ce049414c814d02422aac2db825316f2112401941578046055c416404594de29c46f886630089065600681f514d906063318bac82e7049414c8b2914f103d607a8b5f1539059e09a8c8c8223376c0884095945e02520b0ca6d19b62a5a06dc8a701b5056e006859d13ed055e0ae812d1516000a0a4cc8b0d561bba06dcb7b0d562f9206bc1c7136902b626882f7192d026e4da8b31187a3012047cc79058632ac3558c8b072e15bc0b3400394e2000c42881c905d6035c00f8337011e117c0c0408f90a2072452c82eb01ae007c2db8337015a12fa035c44705ea325c05689eb02e5000e53682af03aa000c5368851001a035c2d48721028a073404d895b14de0ebc049808f04a60a2c0d585ad0ac21fbc2a086cd034217ec1e040038006296404d806b177604dc0ab406b94da01aa068c29d08860652035ca6f01ae) (ReplayFast.packedGroup 6 0xd463c83970056023c014403594da06fc0bd400b94e200c400d81d7006a056c077812d02ba3314645800b00be01741c881370112020c5f98015031603e46ed802915ee023a030ca6d0ad229c45f980db0051017e64582d1193501765368569198a058c66d805182de06b46204035803600c40b180a100ee00d4061403785861aac377403580ee02840ae8082806300340018329085a104c2e2401b800a110c006800314da0014194842d194a0af414e8531006a006c2cc80048037102445f80e106fe0be4157806502ad00166ed800502da322a002c00d14da29c40028bf3019a3024193875703ae331450586ab0ad229bc00d84ed006e15bc6208391007600a600b8df114de198c72d81630efe052c21b8d8c8043005c0308044800b29b41578004803704ec0b180b3014201dc03e81630e56190a002c00d14da006c5a18029001a29b45388091085a32940188a6d001a1c4c53880910fb60084002805f00ba0034536842d0162039c028882f06d61e0202ec05d001a075c53785f30102253423082870bc601aa02ec3a7062a00345368413085a2814414882f016a1e041b580e6806300d4129800314da003408d87130fb629bc0eb8b710276104c65883151706019c28081bf04de02ec08e802d019d00a65368003001a0174014845f153603cc05b80b1017210b406a81d70f0206fc28a850706b600645cb8b8501a600c2039c00d14da0a1c0df868a80cf003453681d705161c4c3ed8bd50e821a7434b81bf189e0f0a02ec00d14da2a6c05b80b1194a075c0df8b9280530034536801b153602dc05880b9016a10b40148b43194a0174536800d153603cc216802901aa2d0c65285b70ab2154c5378689027614743f781850262094c17b80d1192e20bc234846302c6017c13083151776173448d80771089017602e8a6d001a1c4c22385c903ae01c4102831500be049c2358465191d017638981d702c60174033406b965a29b2033ca6d001a10b4652803518a2094a02eca6d017e1e0200dc00d14da2d0c02e8a6f02c604ec0eb806700e60034536806714e229bc09d81d70e56058c14c8b43085a3294048806b0ac22eec0fd80d904a60bdc05f8399033605dc00d406b94da0034048813b03ae1cac65285b702c604942168173010e02c40738051105e01ec27e8b3900d501ee247807b00de04d40fd80d900c501ce54d80b102e615845dd81fb014201dc06c80c300c5019e536800d1686329422f807d0b4229b4006845f14de29c409d81d71686058c21685590aa6019c03585150a0e298c1b580e680d729b40068093194a16dc09d8125053210b40cd8c970f021fbc2b88219043a209c1298c73018a15d40d881af016202f448781df01ce0d2c2204067801a29b45a1842d194a035454d80b9016203cc344819b0f021fbc06e405d83aa29b40068703168632945368531022e094a00dc00d14da039c06f80b1042d00660788a6c802f386c001c0cb001a29b400b8003037e0a1c00c827707ca0fcc1fa847514e1006653682ae802f005c0be88510e2e051200bca6d001a000c0df8287002e0fd44f6401794da003400181bf050e005c1f789ec802f00345368003037e0a1c00b83f313d9005e0be801710a200644f38168803300340be88510826100c2c780190cda19c40548106803329b4006817d0e2e04f4209892703ea29bc04e885100ce1584035800d050e006400d8bbf00ba031a035c5b700d6279c04d406b801a29b40eb81bf050e0bc417589d71725019e536800d03ae06fc14381ab01f6019c536800d03ae06fc0d5828715ae0bac5b386a680cf279c04d401790a205f40a6800d14da000c4288a6f013a05f408189310fa224f403582b30a5206fc14382770b1e0fcc1fa8067191636340a88d0503da2fcc0398c790616282c6008837126624ec0fa8ddb0a02270c00b8c470c26029c66085a90fea1ff4098822d14e202ac3208c66802f00345368d051802368472d81d7198a06fc14386ab18f20e5c2b7817103ce24ac07a8cdb178a005c085833300d203dc57d8389071a0504690813f00e204cc5cb4073801a219c03a4067801a29b438b813d03ae06fc143813900ce28bc03c86e507b6248c3458093020a2e4c1c082eb068a026c26889eb0145019e536800d02720acc09e81bf088e1c3c16e882700ce0434218406b801a29b4001817d10a229bc0818717013a24c449e87d103ea06fc143806b0e2e2fcc32f814719160524053800d14da0c5430981f502fa21440a385b70302311c06b89eb015901ae4cd82af147631fc1f983f50b6e01cc07683eb012a20bc03582e50de216a4413806681db003453681f50b6e075c0df8287020e279c22f814301da026c5bc82f104a601c45c9828b0ac22a241e08a70814f00345368d8d02a2000c68281d7198a06fc0f68a0b180220dc0be8e5b1bb629bc3558037133628ec0b883f31a1e29c418980f50cc601d463c83bd02be029c199806916de37c46fd418194da003418a81f51982046c5d24147801a29b400182ad0a5206fc4fb83f3062a184c0fa88510a320c4c2db8a2f00f2051c0568c4682fb29b40068003177905ee092803c828f29b400681d7037e0a1c5c9803906ea104c41440699cb601a42ce8146812b0254006403d801a075c1438867082600f409e8315049e083441440c185f2111c060417780a2))) (q (q (ReplayFast.packedGroup 5 0x53c0748c9b1b1a396c600804b13e607d40b082ab18120074011804314e500760078dda802b00345368bbd0012001400b800d14da29bc53886631be2376c0df81ed099634140a789e71b1a326c600804b00da275457883a300d203a42ce899a801715a4536400983ae3312003cda1000b0c540018a6d001a00240df801d081200b4005802b000600340038163001200740168a71000a104c00a83fb005e003453684ff088e0be4172834706ea0d3c0ed402f826e01d2015cb2110d205d4015402d801a105c27e811e80570034536811903ea07c40df81d7024a0a6434481df115613dc4e0836c803b00242c3800b000e053a00cc14116ee00a40d78ad4802b0034536872b001604640f881bf03ae0a64537809f082613fc4b989cf026e05fc0578cdf0322021c02d809913c20d1c17582e500e204542b0825700fe0054090400b94da003408c805903ea07c40df812500c600f42098231096604c436a8bf714090016536800d053232940028a3b085a266c0ac826302aa16742c381f1023200d40058079105e093c17c81db0a0e298c1b580e6801700345368ca501d604640f881bf03ae0564216807317260bdc0058a6d0a0e1e0441f80a48017039410b8219012220bc2524009800e1c5c004859d0016396c03e89c90c19002e003814f002e002c682801d18f20b0c6558c8b0fa6075c6628a0b18021254004859d000e29c453786631be2363441b8ddb02c2052a004c00b14da00344cd400794de29c40018a6d001a027c14e85310652075c14381bf18ae166408c84090116001c03c868b00322e4c1248295194a184c2498009139e016c02b8777005e032413e82d916e21fb43208127144a1a64656400780060034536800705f20ca42cc8409023207a40df828703ae110c298824f142e011c0dc804d03b9001e001800d14da06fc2cc8287003a022c194840902320a742868443192e076c63884af115604146528b45054621a400387f70eee2e9200ec00d14da1fac00e402994da34843928b76803b0034536801d139e0a1c0df871701c610d200ec01d14da00340df8287055a04e4042827b0056003402982870a320c540428028805707d430985b704a62e4c2d4812300f21b540608166805329b40068c470f02118c417846500f201aa00dcdf1009d002e01881290062002c0098a708017000c536800d00621c8400d81d70ad233140b18c8b05a2002c6c68cb102a200a4050807719b6326c08c826f1bb60474016803518f200dc4538c4100c204bc3214029800629b40068031003629c40eb816300161aac6c681511962331464582d1023209bc19a8ddb023a00b45f982ed1416) (ReplayFast.packedGroup 4 0x13b473581f5050e1aac331809f1cb6158455a8cdb114e3104241804b02a6006c01984ef15e22e340898109020200645368a6f001e003404f81630ac2104c0fa81bf050e0abc0118003001e29b400685991772136c0b582af057a104c18e83f913ce04f405087c9161a01fc0878001150a01940124023977600ac01189ac805707f4096815d03b216b402a85c101262d7200ccbf3003218243fb81e303ca2db41e0877718e600e40208a22804f2d2c5bb8cdb114e3104241804b02a6006c01984ef15e22e34089803f125636340b2825f025a009c26f872901fe2132013c00d050e110c2098096804300240028c7905860b3450584ed0096376c0038483093239ac72d8020802b075c0048c79058632ac645803b011e2fd45f9801518110076005800918f20b0c1668cab1416310466d88a68033003453681d71812263c64c4015801e00144f3872102c61fdc4a5867d01420782009c00f14da00343f58012801f00345368bbd00120054682816100120034002800714da005c00e8c8b13ce29bc53886631be206fc0f684cb0d56341437782c31476266c63c859d0b0e163c0bc8c9b029e03a40f98c010096363472d8ddb13e607c400c800e803b00140038009002e29b400689e714de29c43318df1002a06fc0f684cb1a0a16f4156802718f2)) (q (ReplayFast.packedGroup 3 0x3632000c009001e001c000800300221c840b1812b19b6322c1688c9b000a002c004800f02c6310402888a70f9201fc02482ec800b0014536800d03e207d41c4838d02822ddc01481af02ea0abc62e8812800b12644f98017000e0024005800f19b6143c00080030022322c1688c9b05fe1e146ed8bdb02c639ac72d8044800729b4599800180260054007801302c60074010800d14da075c004800b002e001c5378005001e058c63c82c3059a004c6558a0b09da39ac0fa81bf050e198c72d859901fa376c01380090016001c00b8005001e29bc536800d003e376c275831d13ce1c8463c82c3059a004c6558a0b1916) (ReplayFast.packedGroup 1 0x180010252003a001c00513ce000a002c11114dd000e0008a6f001e01bc03b808c800329c40018001029e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000080000040a00000000000000000a0085020000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000080000040a00000000000000000a0085020000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000080000040a00000000000000000a0085020000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 77, 84, 86, 91, 101, 103, 173, 175, 182, 207, 230, 235] 0x840000080000040a00000000000000000a0085020000820000084000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
