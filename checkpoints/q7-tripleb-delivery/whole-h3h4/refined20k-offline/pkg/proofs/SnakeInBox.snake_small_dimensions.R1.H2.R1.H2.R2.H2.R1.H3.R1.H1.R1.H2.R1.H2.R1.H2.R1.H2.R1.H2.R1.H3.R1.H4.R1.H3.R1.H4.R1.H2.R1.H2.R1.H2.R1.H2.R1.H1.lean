import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1b43582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x102a03) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe61ac31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219c32849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1101b9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e879) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434865) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c63867)) (.fork (leaf 0x115195) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21a433829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e478881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f47a8bd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464851)) (.fork (leaf 0x10616d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4e01c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x1622bc54831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19626c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1181f5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb0d5a2b2)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d44a835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17a2ec568ab)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x112a23)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba344668cb)) (.fork (leaf 0xd219c32829) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101df)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x11219b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x1161a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc568ab)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438841) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469853)) (.fork (leaf 0x1021c436851) (leaf 0x12a824))) (.fork (.fork (leaf 0x103145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc558a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xba56d236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3184b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17a2e45a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x101163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f478881)) (.fork (leaf 0x15e29c4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10f18d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39452865)) (.fork (leaf 0x11718f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043f841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c71867)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2ec578ab)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20238460881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x10f195) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x6704e)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x10218428821) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a044d4865888fb1bcc5d386ec889f0424085829e889b207450489be8873231c465829c86c70d941b1829a886b103c4d28b028867226c57f426d960223f4136890088573e447d042db85b637b2214c2db1bd5108e16d8de888370b6c6f3441185b6379207ac0f51a09101e07a8d02880303d468043ff81ea33fa1fec0f519f90afe15f8cf687f70afc67a43f7857e33ca1f8c2bf19e10f7e15f8cee85830b0466c43d58582335a1c6c2c119a90e261608cd2870f0b04668437585f231ea1b3c2f918f10d5e17c8c7686ab0be463a434f859e3162170c2e118910d361708c4685db0bb461d42fb85da30e2162cc2b05f60b1460e434b85f630621a4caf70b610cd6579859485af2bc416b42d595e20b52199cab3106627da198c08b07de03ea197c8d111b60f941df43158de62e4c378430f86be0a6a183c4cf060b19ec378430395fe130c178833a86031bdc33386d685ff19343278b1085fb206c504884e85eb0a942f388d30bc10bce6ff8e0105bb20d41798afe85b737840008de2858f1db43b787710ee60a8445d88bf16210b0e4a183d3078900a607d802902010b0666682af199d0afe675868719d90af666d8b4519b903d667c82b319f503b60768ca48017002c65a8ca5057a002c17b82f9196a03d46358c7b191a002c65b8c95193d0af663f8b3d190103d66528c611662318a005c2fd01ea0be463e82f718de0bd462f82e1189e0b0415f82c3058e0b6c15e800b1f3e3e745ef400b80162fb215ec2bd17f50b6e16d8c04858f0b1c60942c38586308a15fc2bf18650b0616e8c4081eb0be417b82cf05c20bb46488c9318fe320463d8c6b18da318462d8c49187603d416282c11836307460b8c0b0312302207acc2b01ea309217ecc9519450bee17d8c070546302217dc2c118150be663882b118e50bde16782f518b90b3e17b82f9059e0b141608c2d185e309c60d8c1d182e302c0c38c0885f30bb461e42f785c2312a17ac2f505da0b7461f42f585c23132176cc35000630da170cc43054a311216ec2bf059e30c215fc2c3057e3082161c2c705863042163c2db058e300a16dc2db05ba3e747cd8bdc85bb002c5f542db857a2fe2167c2bf058a307a15fc2c3057e303a161c2c705863002163c2c7059e3e6c7cc8bda859f002c5f442c7857a2fda162c2bf0582303215fc2c3057e2ffa161c2c3058a3e647cb8bd8858b002c5f342c3857a2fd2160c2bf17fa0b041618f951f262f52161c00b17c50b0615e8bf0857f0afc1608f971f2a2f5a160c00b17c90afe5f982bd95ea2fba005caf117c100260048b8b00150aee0048b8900150ae60048b8700150ade0048b8500150ad60048b7b0015001e0048b65001500160028b21000d0ace0028b1f000d0ac60028b1d000d000e0028b1b000d00060008b1900050abe0008b1700050a960008b1500050a8e0008b1300050a8657b8af316190a7e57a8af116150a765798af716110a6e5788af5160d0a660058aef00110a4e0058aed00110a460058aeb00110a3e0058ae500110a360058ae300110a160058ae1001109fe0058adf001109ee56c800a84f32b140054277948a002a13ac84d000d09ce425800684e32124003426f908e001a136c845000d09ae421800684d321040034267907e001a132c83d000d098e41d800684c32024001425f8d36001a12ec699000d096e34b800684971a5400342118d22001a107c68f000d082e346800684131a2c00342078caa000a102c6530005080e30f80068403187400341ff8c32001a0fcc617000d07de309800683eb184400341ef8c1e001a0f6c5dd000507ae2ec800283d3175400141e18ba2000a0efc5cf0005076e2e6800283af172400341d18b8e001a0e5c5c5000d06de2e18006836716fc00341a58b7a001a0d1c5bb000d063e2dc8006831b1614001418b8afa000a0c4c5770005061e2ba8002830b001c2b980048307001c2b8800482fb001c2b7800482f3001c2b6800482e7001c2b5800482e3001c2b4800482df000c2b3800082d7000c2b2800082cb000c2b1800082bf000c2b0800082bb000c2af800082b7000c2ae800082b300242ad800a82af00242ac800a82ab00242ab800a82a700242aa800a82a300242a9800a829700242a8800a824700242a7800a824300242a6800a823f1524004411d8a7a002208dc53b001103e629b800881ef136400440f389ae0022078c4d50011032e182800481930c0c00240c786020012062c2ff0009030617e8004817b0bec00240b985f2001205bc2f7000902ce17a8004815f0b1c00040a985820002050c2bf0001027e15e8000813b0aec000409b856a002204cc15f0009025e0ae8004812b056c002409382b20012048c1570009023e0aa800480f7047c000407382360002036c0a1000901ae04f800480d30274002406581360012031c0990009018604b800480bf0254002405d8126001202dc09100090166047800480af01b4000405580d20002022c065000900de03080048067017c002402f80ba0012016c05b000900ae02c80048053015c002402780aa0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3ea3dacd3b0dfe34f228fc51f16051ec6206829a8b130a8c42a85ab0b110c1637b83048f5f11f434486fb05411eb6496893516211cf639e8c288bdb17b47b247ab8bda3d8a1abc357195d1aae3558c548da71b4c63247a982da05d418747a79602207c4b788fc8f4308645a3821c8f3b2c041e9881f12090d4672983511ca91dd66c487751b151e6e75089251d451dee6c4877b1b151e5e43e887b144a2bec0208af88f2b1fac2d086f28f271c340ea82a1000a0a7a3c8cdc7059e37123c7cd971b122d846c5478b9ca622ac72a4789925e2c423c3c08d01121d7a3adc3bf166e0f223acc7eb0f751d5631587ba8e9b1f343de44cf899e28ec57f474b898a0d9a34dc4b70d360a823a0ca89150a2c4239fc3c516da0efa1b3c49716de123a1acc921123a2c421a7caf901ce2c94071434194f6232458042f9899a05a424d42f78b1a21d2167c7ef15f90b0634286e8857f2bec09d828303250af61a08afe827b0a8c2c4413b827604f457d40f58cfa1dbc3b140ed91a6233c14e40eb81fe2cbc08240cd9ca60d6472a400b857a1cfc07a82bf05c233a41608367069e002c16782f705f2332465c8ccb18fe32540758c7f197231440668af881d7316463680ed18fe32e40758c6081db31ec6348c79191e327c0768cb0869f0d3c6448c9519390d9e64a8367193e32cc0058cca8e7f05dc68942bd9a4e349439f8d15057a345a39fc2e119ca0fec20383d582ee3442170c3d50e7e0d5c65982e106ce328239fccc706ae32b46528cc519762cfc65c435785c2325464e42ed858a3212170c2c5069e322a162c3570e7e1d0417082ed0e7a0b123a0c6ab18ad1cfe3698c668e7b30940298c268e57374c0038dd48e3338340028e0e8e2f386c38b8e1b063e387238bcaff10ae3872388ced707ea3b52370c6e116063cdc5138f348dc33cd42548f368dbb3e0415d8f8286eb3e240048f8a86cf0d3c64783750da60bdc635434f86ce1b74355834e8dbb1b4c63446ab98a22be403c8c5282ef341c0bb8d0715fa1aac684417795f605dc68446db8d0a1f943b342599b1209646c5453f8a7e141c53a46d398c2023463146c79c9a39847318e531caa391c5ba8e3c8d7b1a143f285088d6f0ac414f46b585d60c64164464f91a2193a352c81d12091a7633d86ee8d37206443e469992da25ac58846978ee21dbc25b4695915a1a52238cf1908e23c6a34ac8b105411a4e58085e912721a3a348c6ed0d12075c150468f96021a2c5e589028d1b2c0c4e08bbf13851a2e47d8b008d131ba410486ec8ce73a847518937160119c60ea81908cdf29d45e58a7c861f0d6c1874657951e2c0a05cc39101720e5a32ac6d315f5194e3558afc8ca3078c0f2829a8c9f2a2c4cc8a7e8c9b2bec0b4813395f604cc0de81988c8f090c099821c8c83079403746339606129c205844088c31184231829e8c63108420f829a8c3f22e446182a08c3b2c0440f896311a22a2c30dc8fd160118664de8b028c2f091414f461585121ef2309ca390dd1184678c8a0d1e35183e24283930c1b24cc49c82a08c171c1c5884609842e2cac10d4607892e2dcc24845af9606118c09a844680a7014c2d78afe886b10d424846058e321c5c588450791d2141a2f8c72f0e5a17be42c829c8bdb3d7c7b08a93160117ae3be87771621177e3788b8f0ddd177657e87e70e621f022edc781162117665078a15162114e629c8a74867f0cfc57f45d79a82355a2eacd890492362a2e9c5f70ec916f634185bc8ba32bf435087c48b9f1054261848e8b9b241458045c9947a16d2102c1e1040a0a722e3c833147214c22e2c4150b87131424745c18fe617f439b854c8b7f11dc58745bd956a12e42ddc9fb178627fa2dcc6a70b6f198c32c45b5891e2df42494307899a0c1a2d8cf49056e3d2a2cccf191e36286450d82a08b2b0a9c08245878542161640c89048b072cb407f458194f22ee453f457f9cee3a222becee1056a3b8a2b9cf6b0ae515ee40f8b028af30d741df457790520a822bacaff099a0cfa2abc5571ee915ce2ab8f728ae3281c5028b1089cf1a7c34084e68adf2abc5538b1084df09bc13988728adb098c13288728ad72b4455787f115b9084657d86d304221b422b4c82904de159e4fc8bd313f9159657f84c30681158e2048b028ac31c9432c4549957e15222afc6f90dfa2c42232cf1908ca3c6a2aec89f172622722adc875178e21ca2acc9291621155e7b782b91ee1155634289f68aa71fcc2a645518e761ce414e454f897229d22a6cab50a931a143af453991ca14e22a3c7bf17721f122a1c8a7144221da29fc7370e6a0a7229ecb77078114ee0f6829c8a73238c14e45378dd22eac3754535914a229c588453195fe225c5e3889489eb289451684f51605149612d84b68a3f207c54589bc89131224580451589720cca288c6b50d860c52284c731156a1d7a283c8e705390d0e1a18afe89f30ae429f413d827a19bc58144f7881e0cca27ac403092913ce58184410892024c230829e89e32bec2c886fb0db113be55b875e89cf0abc39586610cb113865488a7689b71c4438b848489b31a0437444d78d3e120226ac009159e28d45578adc89a722645e1889c898f29f45e68a788973269c4d4829c896f22a445182a08957101427d4485923e121224fc36906d60a6a244c26d1202121649182a08903) (ReplayFast.packedGroup 6 0x3ac474a8e791d0123de58089630c3523d657e86a10f9a1efa366cafd0d5e18bc1c646b98d9a1ae43df48f384ae084a478c4a506161252211cef11d9a108a477cea71d7123b673e8e9690e339f474848679cb239ba179c2f31c8521967168e428e5738b472447178e561c5a42ecd8f1b49213e6c78daa909b35946bc484b9aca35fa1fec3fd1aad05de0bb8d328f23346c699471982ee34b2208cd1b1a590fde1aa87911cb50d5617987191c890bce179835507ee10446fb42f385e638ba1aac84b06aa219c6de484b8f2621946d347938e9a21746c8474d8dc2213c6bd46e18dc221346b346e187fa212c6ac43fd87be0ff46a143df82ee0f7c6974177870e05dc68e46dd95fa05a40c0874d15f517b61fa89908b7b1c140e687928b732bf435787eb0c4e1eea2b0c6ad133a0abc34086650ac116ce0b2815d0b79150615789a30e7216e21fccad713250d2e56b85b285bf0fe416f42d98a820b62162c2c519520d2c3708cc0870f0b141c386dd195516c62d885ec90d321a443848eb9e2e3c9a46dcf151e4d235678b8f2491873c5479248bf9dee3c2245dcef71e0d22e676286aa91673a7c75a48b19d3a3ad2457ce9f1d6522b674e8eb2913f39dc745489d9c9e399244dce511cc922667288e66912f106c71c42db9b620b6a44acdb305b5224e6c38d9a912336146cd48859b0e3672441cd5f1ae1002e0058d4e9103002c6a642c591020b1464348819906326a1bacf7906e9101e7bb837487f73de47be43d59eee3df2056c0ad1a6d0d360568d34801702b40058d3885c30d3468f40ad91020f5420383fb015a0b846734881869a348a43fc34d1a410dd67bd83748aaf3db42ab45ed9eba17b2438cf5b0bd91eae7ac87aa90df3d5c3d545b19e6616c2434cf310b611cf6797873c8e233cb439e46d39e561b4a355ced30d5510a676884288afb3b3c2be87111db515f62be8ee68f23390438cc2f31c55106e6fe841a880337ec20043ff9bf20ffa38bcdf507ed0bce20887170e3237cc1798e028e331c6470847178e2e387a16dcdc305b50fc66e083f0871336fc1c4472b9b760d52208c86708221cac6dc87911b911cae3958dd690cf368c432cd8d10bb35dc427cd63109b3554425cd3f07fb34ac1efc1771a310e1e65f834a82ef1b840bb83fd07be337c65e838682ef05dc68546e1994e1b766418c9685f7305c17d442b982a0bea1bac42b06ea1b747c3437586ea3e3a215c42b0dc21b747c246e186ea3e322d8c5b11e8e1b8479e45b18b623d4239ec73d1e8a1b8479d473d8b623d3a369c6d31e861b8479c46d38b623d32355c6ab0e223b7a355c57d1dd510a621487111db910a62be8ee88847108c3888ed8884715f4772441b8836108c1798e0a88471c6470c441b8e2e389a200c40108360bcc704441b8e32385a200c7171c490ffe1ff840105e6381a200c7191c290ffe38b8e2287ef0fdc1ff82f31c090ffe38c8e1287ef1c5c71042db85b60fdc3c88dd087ef1cac6ef43f188520fc43c88dce87e31cac6ee438988460e243c88dcc87131cac6ed435588360d543c88dca86ab1cac6ec434d869a10040568ce307ed0d360bb8d0e86970d2c1ff83f1071233821a5c1771a190bee1aa86d30d560d3417d834b0e7921260208af8881f103c4cf8b02908f3cfc2678f408c17248448e860b09090d06282850f0681190615280850c810496157817b029204923c4cea11d4619cc3c4480f80022174417880e908b2c04545879c8bc30a942f285e08d4b2c0449586a48d3b1bdc34e484386c20f9439f406f854a01d4037475595fa1fac3aa43eb87d624ec1e246b580021ad2420c2a5014a0214037483f95fa2b543aa45b7855e16da2e3c2a50c8115ae2e38afe89ef100c27b4009801215aa180c30115f50bf600282fc8f1b2a344d08a7689030abc24044d7855e135a222c39716d60e6217ac62d0e4e0bd21cac39b165e0e520cbcb0301820324222419595f606545a081968c4317a4158878d126a18822c1c5830205139e4d484e68abb157457f45478a8e2bf2051c2b10145200600388008db31b6457d483d8002203a41dc2b7149920e64df8b02906f0ae45634835800a213a2a2c89515fd0aee15d854481c7038c57c47c18f822bf23dec7bd15f9208e4818b00901b23fc58044d593021352164c0010591202e4808b008b97000c2e54809856a265a269c4d315fd201e44f8afe900b227457f480391322bfa220c44116051ffe15781248ffb0a9403740e781ce2be206fc0df15f103860708af881cb039457c4031854600c2224c449160510fe21f8b028ff71114581444388862c0a223c4471605058615981608337066c57d47f7832a2bea033c00300cd06460c88afa8feb065c57d419983322bea32cc2af0cb10cf619e8afe8fe3270458147ef93862c0a36ac6d515f51b3e3678afa8daf1b5c57d46d18da22bea3f0c9c516051f1615d8ada868b0d1457f433b86762bfa3e1c00915b91efe3e18afc8b2726ec581454b854a1782235c7c515f9119e3df8afc871b1eec57e43578012152a176c46708d62c3a020c0410b262bea056c38d015a330c65d8cb902222be2056c35715f2325464c82ed18fe02b464047d995fa1ef45d787c08327064c57d47d786320c8414d47d5956a1cc433747d3818602fc14d47c787a6258c1e147b995aa0efa3dbc2a70096))) (q (q (ReplayFast.packedGroup 6 0x1b846bf48838016220a434c84710d116c642385b08e7b211c39e4711908e1c4245fcb7b117d22ee5bd88ba88532b6c21446ab95b63b1c3554be996f63bca5f3cb7b1de920864108b008a5714ac26083e905560d5a5f2caf9021600ec073414d829a1ffa5f1c29b061e0bbc1c84033832600cc0cc47598eb22bf25f0cb01053a2f64409861a97bf0f841df4a3b9476123a072c0e51646038a5eec82f15c92f6e4068bbb10152f6646b88d905392f5e55a8b3d95162cf25eac0ab02012f36266817f091d2f1e57f85ad147215125e1cd8904ae362a189c3a107522c3a186c30d06260a6a5e0c731156e29d23ddcab50d0a1d9a2eecafd0e622bf42ee87e7175a1eea5dfc99912ca1fba5d8c6111e412eae40e82a097530bec5bc83df0f6a175a5c0c4911702124a5cfc28301bd2e5e4bd895c965701e430d40e195f2038459580e4972701dc122821c896b04e401f84b503392e2e57e84670f7e189c2a84b899c7e2bfc7308e63170f0d447238e291c612e163b08bb10ebd2e0e428885505392dfe57c835b16ee29043e34b6f862222061e7853d8a7a0f0a005cb7911022dfc6948b7d16de002a5bfc34d00152df658d8d1496f73bb42078eee96f3336c09d8cdc85f70bec57c4a85950a2c025b8cf7f06e92dbe17080ac96db1ed468b4b6b95f600d42538b698272064a5b2cb010bd224e43454b6395fe10cc34484b696bf32ec0888cb884d309a44ff462983be062414e46258c4a18a414e4b5d809a298e01a8030944f17dc53144a9944e12a4581426b90ee09ac43a464b84161baa03ec6050b9501c603e807084d309a44fb44fd8a2613f427d46498c9619245884b5b894e12425acc31b169f0f843ad4b4b8dee19e437942fd90520bf25a2c097053d2d0e37b867906292b1e25b8ac6952b39cc7438e9915292cfe25b82a1103621f259ec99914f12cee55a8a0c958b2b1443e4a2d915228b21a9c353053d2ce629184fa86032bec37b866706022e3436c4b31893a2c3a597c6f705412c9637c86ec96433c4c4758a891e423c8c2328f0b1e1d2046408883c963f36243bf8d8a8ba73a0474a8eaa885712dc34b85d2858b325416242fb8856010417d4b1d9c62391a38acd3b0e2a34f258dcd3b038a34f258ccea1075a3a8a58bcafb053e243c404c03b0ef9182e305880916212c5633d89ff04ba1bc2589ceff1e1d2c3603b8460961702343af4acf85821a145674b099ac235a2583c6790de2096c3b44b0585ba0e6a57bc6790ece096c3784af58a0a13ea579c3e5020602e42274aef9b121e0c6c5460d9d4218347514aed83ee07bc4054aeb840607e44054ae98272111a573c76504161d7a0ffc5cd03fe186a572c81310792b8e03f80a295c328b457d84a71606207c51381ca95bf2bfc4018bc1086528b62c88a2d10f12b7669d87051a792b6e76489051d952a166f788211be1117e22f8a8495b3207c4e34ad7889e038232dc65b0cb12b3e0d286f0952b22cc47c88b91d8222ec2148a94959302341c84aa58eda2a92563c2a10d362064562cb8d10f516164998584958719ac5058592941b1dbc5064abb8bce0a72556c6590539209e1508485104e246a555c65315f52a963b98b1095473a647574a9f83ae06cc379407180e21ff254dc4c309312506027894081e703cc5874a9995fe12dc1508827100d2a5e5cf8654952b230c77a8a891e062a4e7888f20951f0f9c3ad4a8990d21c442ab886f07aa15cc2034a8588ba2c3a538c77105410f061e28b71078129ae6b48d7c90f321dc5dd887894cf179c2a54a658b5a15aa531c7710ec929862c6829c94bb1dc42fd876494af186412587e094ab162c09e4a518cf21dbc3b3425f84be083c3b34587903e072e43a81cb10f912265808489090a17a42c34a4f894e181a526c4a705f1292e580881f1542186a524c4bd093a126232bc6850c062afc3af450f8a1e195a523cb010bd223da4cfcb0312ca267a522cb0115421e9a521c7cd0ba1290605880b5053528a62678492942f133c266854494230a744e4813c941f07f40fd8902941b19f43b3477d95f61fdc5a1819a8b8705a42e14777896e1df43bb49e58d620e323e0c38d175a1f024f0c1f303e2240a4edca390581274e57d84af0272274c0ba819293a72bec2578139059a270c0c949c98d5e1ab414e49c58d6212424e1c16d053527061f280ab079526fe51986fd0dd926f62a2880304ca1a424ddc6a90d4e0a724dac58d0279171e1af80b10b8d26ce09581630ffd26be58085e7154223da4d5cb031542207c41c45b78d4e16da47bcb01103e23da4d2c2a1096e20a4403499f96061f843f7881b132f19ac150496792c2259c2b849959336267414e4993902a20f24c8c16915f61f34329846a931f12944a749858bee1dc44bfc76917521d924a8c99b12a114ce293853314e925f614d8651024925965048a0b054117ce2f985e092bf103c201841516062a3453b4951902e203a4a7c49116a212623d8c40b0f6125263ef87cb0a8d250601a80b502ce00c249fc2ef059124f60fe81fb053524ee57c828300ea037a494c7df0f921f0248ac1490ffd24460c88b490325243e0de81c1053d171e04480750b8d243657d82830256064a483c6230a9524164b78b0092070c8c192829a9203258c58048ff9342268c14e47778a6a1ddc25b48fd934223ee416883c91f3) (ReplayFast.packedGroup 6 0x59434f86630cfe3212594c4af15f5091e56a8c1680ff091c1208b0e80bb01fc02e42bd95fe0d1459482bc992315441c64c8f9ca6187c72a44d195fe1344028833a869f2be4084834e991b1a0c32c4c8b81160f941c84c89903224ac4114a859b6e0a246da40ad950a02b45aa8d30815b02b46a44b559a7634f45aa8d28990f39ac1b08e6895e33c645788f1a990b23fc5564c83960619b440f85938b262f3c30c4c7d938a2bf263dc1e30832053263ccb57042531de57d80410506066a480c90110f931d657e87e50d620e32639c85b14a92a6e20a8a9a96bb05d45ae47ef960620e45de87ee98e3023416e891907de0e420e1c6230c4e0a72032caff00a20f9c19d4061838606fc587405980c2019402c80a280530f940144c6f9d0a3c8474c8f111d5e314c61749f393e63c2a636c81301da20f2635c5ad177d2f9e0e489279d563ab43cd8e8d10e115664938558977f1fcc1604bab96062a2c4b28bbf183619a45d54b619b12094c6c548938fce0e32442c893110a36246c58d8116c235d25dbcb03151a186253fc96311a22572460c011002e0c3c17583e1072122fe53b8bb714fd22ee72988c11ca921fe43f88be8d571aac45f43ff8d5622ea1c4c38907fd0d361a68d48950b02b46a548bf97ce22fa20dcbe71e0910062008a85083638ea634c4011c6d319e2008e3488533b0c2144c659602183438587070f110a261448af8934b269457f466b82e619aa590c16b16413096210840d17ae2c0a5dfcbbf16052e7e4648c24896b0a0c25a4b5d814e2d722c7caf90b1a163c5cf8afa97bb21445ee4c6390262c02494ca4315f923f64948afc91c7238c47e4c0b8e4e179c483494992922bf25edca8b133229da4c7c311131d11362268b0282cf012c0b345bf8b1a16fa578c47b181525465ed8b008bc71c842f185f50a951f063e08afc919f233c4a842d590420b52169c82115e20b4a3c8c7930f21318603f81008f0b1c843c24c5f956629fa62eca9114f5316e55b8a7a98b3105c20c829a98af23fc53c4c5591922acc59e4c539d8210a2628c5ad0dd119ae3358b02989f1f944de466b92ca19ac41c4c4d8cca1962625c2690541312637d86ee988f01340814c2595221c8c61247858bce1e12622c3e7079502ee05d8af8964f0404593810297d321fc45d4167814e059c531410587be0ff42eb8b1b1a5101760808b290209016602c805d04310d3e57c8077069d0b5e41082d68afb3aac0e4cbe91d7a15f2036cc43071901a669d81c91a790196032806d04310186030806904312cbe37d8b2e98871cbc396829c95c7008400f80190c2e2b8a08accbb022a32e25bac78b15fd23be7298b751ca9108e477842298830fbc0288102987f2bf435087e50f7d17be42d85ee987b16b440148578eca2e943b140e581ca2be218fc31f10ae2bfa031c21500c6086a5c4cd750eea35f46c9438795f232541c346c78d8e2e2261dc03b03820672571c44f15c5185e1218616987319ec51c8c378dd62ebc3774737960619a430c44ef8c021cdc27748e191ba238414e478591c218042a5477b9b12362c3bd8785162130d657e8ad5053a1544316838c85db043408782ed089d2cc62518b308f1f36643c78d751af909ae43b826b163f2a7c150493f882e24fa351cb1f15de0a822dfc6a30b11074e78c8f1b08e216fa0e7c1cf03a62c3a619c0870ff930c605280a70535302e23c829f1432302a617cbe71e0530b657d816d18211f3e3e78a230f8930ae317862d05392cd607d8b3501f930a657e862f1831309e34387fe984b2adc540412f825a04bc41c4c2385ca0a7a582c831160930660af815b18322bf22bac0510ae92e865d08b0293f728045d389fa9843022c1cb4c1f894e110260ec0490b05306e5818a8b13322e8203cc07915f1304657d84af18211b363668afc98331f344dd87bc974320e45d087e0982f1cc455a8a80982b24e44b28c1380060e9c14f4c11807e064a607c44f0092040a01ec03d01c13036046808b0d7930261f78c089817000c1504c0997de0e44603c08d0d79082e10586ee980b20c441e4c03951a2a02600c4cd15fd2ffe4bd856a97fb04ac5fdc2830429264e42c899297f32bf416787310f810cce51c833297eb2fd457e46cd8fca1b325fbc99915662a025fac7e511e914ee592802901720a7a0c6c18d04c214ea5f9caff0f163972138c87d039609c41504bf1956a29d2592c109010204023f1c7e31649075669d8d3d039a075414f4bef87de2fb60458390811f064c04787f6812308540488218976304340878b0e828704a40a187fe8a9f2ad42a7438796be0e1a59cc50516712dee31386a90b5226d25bcc2b305412c8647f899295b720845c1883c95132bfc51988a715bd211e544884716412a2658188471e2623ac5d88a88952b211c56d8b7b1cc639d472e8a949173211c544487f95b622e2211cb7b15b6108a369c8470da515f656d857c8f272de443f4717950a1c5a1ffca8507fd0bee5bc82fb0f2636aa200ca850801225e5428896869b2de41a642e196f20b820bbc2fb16f205da056cb7901590d565bc8a8505f60d52179c2fb16f22a14179474d96f20bec3a643f785f62de454283f71cdd1c6617d8b790e312fae17d8b790f2636921fecb7905f60ff21efcb7905f60f7a1c3cb7905f60e1a162cb7905f60b12370cb7905f6)) (q (ReplayFast.packedGroup 6 0x36d62eb8d6b1af936ce04587b69897143458742c985d60b2258acb15189536c605f808701f52a4e4618c2f061b2a4c45c4039861a00e26d5c47908f60a7a6d3c819106936963f28b42961b038457c803b161a03926d1c81f151607fa6d0c0ab16dd36762d286ec8fef0a043fb4c4d8d0631326cdc081164d04f60e1829d0b5204f26ccc6230be50a5e14b80fe9b2307ec48a46b58d6a0a6a6c7c08b166931ce167838c823f047c5d8459d8b3a31ca433c9b5053917fe2ff8c0a85e70bcc1aa88671b1b0d447144d1b9a362c0a6c3c11d161d36161e882ba9aff0f445874d7b90ca219a6bcc8131809098e13382630b9935de2ec8931106935ce4918950938f20744e34cc387ae330a6b8cd411605359e22785829acb1fb43e14d6395fa1cc461f482582621ffa408c8251021355e1ae83cf138111262248b028f5f0c1415085a10f5d1a2e40f868a91f734a438c8d56902f205c47d4d5f931a25e42b84d5d96320a7c6adcea1074e3a8a6acc1f103a11bce46486f29aaf175c5b681049317262c3e14c139d423a8c58c8c130c1905060b9817d1a9d049e0a081269aab207c30d4cf396062074679483d902e20bc41e47058e0a30e26a9c7050e1a0a82105c25b041531ee0958c7a9aa3362467f8d8a9a9f259450085bb105219f415041d182561ffa0d1c1a303a21bb26a6c67d0b75352e15882a09a93051c0b04d4387ca34fa6a0c1391965192e12d864a9a7f0c3c1df4bdf86c223445ef4d3984da2bac1504d239a460a8269bcea107463a8a69ac9170a912e4657f84331722201a699ca190541340e2ec883499fb06dc37546b586c61ad2437c86f0ae532ce2878a8b088131fe1ae8b58870f31fc1c348b39a0622ca643cd031965041667e8c7f02090b6e6438d0305b5211e6818846952b321c6818a94975333f463f8ba89173340c45c4867990e219a17dcc7f19fa0bea44fcc87113d15fe643857e82ef31fc0bb42f398fe33f4179474d98fe33f43a6471998fe1c625f5cc7f19fa2faa1fecc7f19fa0ff21efcc7f07bd0b1663f82c48baf33f42eb46e199fa31fc370488399fa220a005ccfd0016357c6b945579a06155a2b9cd030ae534be6438e729a5b33f46ae4d2b99fa356a693cc871ce9349613e81bf0331348e57f8829134a2e442194d2195fe26242d18a989a3f2bfc4c485a90a8929c64198a0093fb19ec50589fc8edf1dbc5384d1d825a1ffa01cc0391961346e09c85050881044e14a811318c134663e983be87ef0f942bc40f38ff603cc07cc44101f21fea1aaccfd190e31fc1aa88671a0a0fda689c5d51ae9344639289289a1f36546b0884c9a1b2a2c5804bb78cca2eda685c24f161d166e2cd8a54909f213c1c443ed87da0d5a684c81f198d049e09387fe9a0f234462e4d059c7a23bc71f4d039ece2b047b4478f9b061e3a680c4b70c3e2bfc261831b05e20f841a245758aea2bfa67fc25704a60a7a48ac12d122933f66a887331aa52d1e257894e8e671ccc57e444988922d1c3fd4cfb8c2e1e8267cc037053d338e1e78ce297171fac5c54cf78a4e1c9a67acc2f1e2133ce5818a090fc1270e0ba89c290bb217438b4cf18b5610ca599cb0314122e824fdc829086509ce1cc8b3307350996132827313f533be282821a99db04e46744ceb881214145744ce985062e4a673c13b107133961f380ab0785338e1f38ce181560f1a66fcc7f194a2d7c1ef4cdd8952124a66dc409131d336604680fa99af04c40924cd595fe133418d833a99030e1c63fcc7f01763202669c5ad13122282668cc671c952ba658184a715d1333e05583c4999b0a6c04483908e4f10241ae8af48e4b1c94393829c99972c043458bc91019332658083c3077e25bc1b085cc998f2c044b185cc978b12bc24949fd93fa2f144ff4cc582f605fc24f43d987b2330e1e683c28caf1fcc32b4c6f810231ba5bcc3a712662de2660cafb007600ac0c84cbf808200fc43d4bed8a5e2fb25f7c2f10a5e2fba65ecafd0e521f6265dc3891b2636a2637c3ad08892a16424887a87e304b42204389950a0e2216dca85110a360c16d8d97112e36b444e83f10afe319c4568e4b17d239844618e7518de22e238bca850e2d32e654283f0912b2a1444a4cb7950a0b6a1aaca8506a90bce54282f287ef2a141fb4ad795f2023c56b4cb596022a4430d4b7996f20a7a171c2e3059132ce785841b1e22211c4758eff11723bec3088f209963030c02580308be3216c2f84495894e125211bc14f08b508a611b82290f4132be54888c914f132b618d8cab899a16d2363ce4d0d8d138646884e0995307cc1b2808700dd2dc6581813708c6111a459ce811d3622cc5f488c310d2155c5b8857310de1c447908f11185e314c75788f9194f1e6c7464b099b2e1e3c3ba8b0895631cc45688ab114f5328e25b869b0b2221e2624c5a51891328633d87010de12c1e5838b9915ed1c6e69d871b1a792f3e2d687eb0d112ca63508b2913892e3642f85ab0a892bc64fb8bcf13f1290e38e8afd0fca2fd45ce8a4295371fcc342876a86a73c6478d8a1b15e103367298e55019a0d4a379ca8b17ed173e54d8b4d0b9d1b6637986f100a6133c19d46d78db22e3436b4c9f8f961f445884c9d8b4a1bec3764c9b800a0a82074c07701d13266261845a992f2b542a88bf699272bf43988c7495c701dc571469f82ba) (ReplayFast.packedGroup 6 0x276c40186af096e310c32587ba911b133c5ac8aff1c2e2bec141868507ea1d6c245847f1aa6169444689650acd354e3f28aff0d0a2bec4ed86eb13920a94481812b03321c146f58d52960f0d745ac8aff15fa385c2b0883d1c3e179c281ca451c05115e2f48d728287133c2618afb15fa0d7470b8a8b0a42207c720848b13c213ec28181430e622a2c1ae87e515fe207c55b8457160e37fc6aa41438286241470141438b9a2cac0a14e4186ba0f943ad4d559532355448585cc9bff17ec4918dff0ec9385e18f83e50eb531be0ff82710b9913be49185e512a1115e15284ef1c2e240a13ec64b0ecd050e1ae852113c211fc24584c109762bec1f28c6f1c7604ac6ac8457072a0e9c1d1827d0066050c14f4e3b864608644814b078fca1cc447189c9160d38e605281670c6110a67558428943f04ac0d38198940b287c50287e0968f0c445a34c458156311271bcc691c9538d601d81949bdb079c2108631093e381a420cded191d07f60fe88409c5f16942194a9995fe12dc54c85a515bd38b66f08afc9733158414e4aad93922ab23b4cb990ed138ae0b681d0932726544c9829c849712a425784a70fc218641258270800f001c5884e2792ca26544ff4de195163782712c685159e1bc438082a098f705b463d4e238c3e21ca549c57f1a5a2a4a610c5271841388614e89950cca186256bc0b915ad387e4e4829d0b561f941604e1d8e3a1dbc3a94a719516091a203cab314e10f561ea84069bab1a146ea4e1b8cf627e270ccafd0e3a1f942354b89934630d2381cb891b6d1c0638087031621385e3438d589c2b0b142084e139c9638467308d2c9c1f00fc1e780de8d6b029435a4e0191da2f9a6f0c999048d375655f883315e136be6b08d69109637826d1ce9b1d5d349e56f818f10f1342e0458b26998f1cac6e98d2f0f1638fc43247179ac21d3442e8d130e2d117e089845e972b258c6638b95104509666c48d8b04b2342a65bcdd51a75322669d8d531a7915e61f0857898db21640b78c6c912b2c044b58c888d3f05bc39a869e880322542004897996e10022abccb7112d0fee2ab83fa87ab155c1ea489f9a4e227a6a3cd271d0d34b66938e84869b0d3469640ad815a34b265ccdaf197134ae6a38d2a8c4b214c3124c9791be325a36cc3150db1224e4498afc9aab258c1fa896f078a02ac57c4d259c022bf2280c501160133de6aa8b00907b266c41e4ceb9b462c0240bc8c7102d32a66928afa971b079c67b457b895e12a4253857b0ab52c865c68afe8cd705f43354adb82d605bc56d499782be2c82212c40f0849104e20989968e3f267438f4b7b99d62c0a052c0a51951290e5218afc8b6f21545bd43498e5a267434185b68383014c1a440678076042c0e0804700cd38362398475089d31ce07d8c729c17258c5cb429797620a5c5874e0997622f522a4c72f0c021f942a44c1d82163072650c7dd194108560f980750429381e03a88409c0b143c28287a7160503fe22780fe9acb0a243de4beb8c02299a38bcbeb0e2d2d065a08f1896f32afc3f28b7895732ae46b24e0386ba333a700c7e50e3a0e32415c2cf07190e26242896510560a8217dc2fb071137fe0fc89509bfb09744fc4a93915a3a645f48eaf18a6262e7858b031df21844549430d91860c323fcc7f9131520d62eb884a905720ac40e8834970b2afc30187f316f31a145c244318212042c5bc442d95f610b421887f583322c8c3fa46218c4214d2697ce5f1a5d37ee47b8a45199d37e62278b269bef1dd46c9432d879e0cb26fac08d08892456174839486cb0fbc1b244b38116363c02984b28a0317a449c895089672bfc1c8853b05ba0acc25b8432851712cc28083d105160aea0b1c1631229224e0e188929be717f46054df19032228c43d4def930a28341504a958f162a526f6c2b301991ade78c8f1b0b3211ec23c86b69bd712dc4fd4d9182761862500ca09105228024cbc1631b211a364cb868c99c30f946704de981160a9c59a45d38ba60722667c3e5199d1fde0df87f6989b106c788471f8e3e31326f3c82f178d2fce6098eaa91df34bc4778bf29bcb391c6e94de3960604e4259850d0881378668785d51b252c362278b0c8c4b260c3128a7e9bbf32dc44b8a9487573a8475183a387460eac5874ddd837234a26edcaf908c60bb458647d38fa60fda6d6cdad19713766152813c9167349c74388b29b570eb45bc4cef827233ba6a2cd451a5533361878ccc89ff13fc27d436586ca36aa6ebc081075a0e4a6eac5bd1a79374e72e8d2e91030c2444045f58efe1da22f0c5f50bc12c5e58b844f1b350e1e17080ad1a5a35bc3c78d6b070e374620885d69b9f07c40f9829a9b9b0d745a741cf9d423a8c6ae83ab0746073a6d5c087072100e61af8039061d2d066d58f1a8e7f0f943e9873e84331f4c6194217842e2d0410c4dcb8bae35aa6e4c12b0335371e3f58c509b8b175c4264dc39ca6395445d88bd16211eae7508ea316322de22b9c7ab0ae537067198e4696f324e45bc4dbf909a21726dece5d1a5e3a02111c223044a0e42078c0f101ee06626aaca8b1aa936ee5678b148d47354400286a29b5334ec69e81d50562354a54ace8d1b022c246d68cb918ce35f46c9889b1c9636a473083891a4e38c444f8e471529343e6b58d75171235f46874db995162a026dbcda90711)))) (q (q (ReplayFast.packedGroup 6 0xf9c68c443782f60a6a10ac1370c11019618d87fb116622e428284090e6222cc4b18ad506362084266848f09322f3466d817b0ca612a421b83e700a201940bd885312b2335436e8615013a085414d406590fa019404e80a5053522e66f08b0280cb01441f3806511560d1a459c31b1b991fee4688361169d1dee4d38bdc8e7f29ec5e98a768e1b042463045b381560a9c045853b87ca14ea216c9990fa90f5e6c98cb8870b1dfc64d8cfe86db331c45942b593923492106cc671c2506c66f98ca4834f014c2984141811a25fa099c7db0ecd03c674a8e330e1900e601c8b2d01e204cc01c8b2d11a104ce57c847f06da0f943ad40f98b662f62078c03901e22be407c84871c722bea07ccb5109222be44f08b5115f60a0c41e80a5120503ce1e683d7078900e601c836111a203cc23f83e50eb62be2079caf9099e03c426280f31606266455a84cd15fe050401c88c911a20d845a88f5315f635d414181331826367c07c848707ca1d6a07cc4cd15fe1e2c57d8283098a3ca47468e3d099612fc5a88b1b168e124471480f9025606c40cc40f9999e0f441918ef91d6e345c17080ad001629041ed8e7904b222442ab889d0afe22b45f4898b18a63abc74c8d2d1cc2392c6338dad1b2e36046b78d4519021e42079c0f115f6129c5a88af915f604e414181b1033100e60788afb156a2bf43988b3d1606129c5a88b2915aa2b2409c8ca9099612fc0d382b501e200e457d8ab515fa1cc459e8b03094e2d445948ad5027232a4265840f1bc611043fd80f901e62be41eb84cb097e2d442168bb1079a02ac0d481ad041a333a15aca790a1e32cc21f84870e7e2be2106c385020d00e60788afb156a2bf43988b3d1606129c5a88b2915aa2b240d381391952132c25f8e8d0ef6345c17080ad001603c42628afb156a2bf43988b3d1606129c5a88b2915aa2b2401c81a71ac235b44428d751b02133457f878b1c523adc5658ad1027232a477d8f291c7a132c7a98b1b081e378c3fd80f3056a34dc73c8d9f0aae22742bf88ad17d208346a28c810f211dee53c850f196610fc2438af90e7f103457d813905062dac5208cc30f6214f403a83d11b0e084a106cf0b1aea35a45848d7d1b5a319c7258e611a5a3a647578c53190e30bc0e48f111d5623ac74a88b91d023c846e98f1b1c8e284c718877b1975069e57e8afb01e22ad43988b3d1606129c5948ad516a204e465484cb15222be453c828316d6103c0cc8de3088203cc0d3820d07ae0f347158a41061e0f1201cc0f1156a2bf43988b3d16062bec2538b2915aa2d44564898f081a2d4457d80390e7d361656a8d069ae72be464a8cde9ae3398444f4d5d9cf221c26acc81f1a352a5671e8aff1aea38a454a40f181e22bf43984a3d895212bc22ac81f10e903c607888d901e2115451e8afd0fca35641608cd9097229a40c5838c9ab32bf435780f10d5a2f626aac409149d20264048afe98232bec1418c10935b26b443a4d538d0a2b3c08fc75f023e1d9a18bc3170591350657f8e3d0f1635ea66ccab50d0a15343dd8acf023f07d408f4c3795de2f0c65b4c33973a1efa5b4c3111aad0f6e1e683db07890ac606682b1191d115607888c915fa1cc41b087e507ca11524ffc30f18650d4657f8e3f06a23792385c4850e160d62284c73114f1122e5458d7084d30a0c5b4425f87ca02ac1e240f181e22be208fc9ff04d2097c15040f1965a2bec57e873117ae2c0c2538b2915aa122c57d8b2d15fa1cc45eb8b03094e2ca456a828316d603c43038b5906be1ec2078c0ab165a2bf43988ab50db61f94342850903ea2bec5eb8b03094e2ca41418b6b011a03c424387b106be0f943dc40f195fe2bec596873117ae2c0c09c828301e2129c55a84cf092235046f180f90fa629e41f289a71aa6014c2d680fb023e040a245c48b0f520f943ad4b298e622f5c5818ab50faa29ec2078d4095930c8c20584908e1b391c6de445588b2153422a8ac88a1b0c4459443fb8a1a36121bac3fb06e90766001870d03b12de60408102837306e466c8b78984312e41234b2d95f6050c5818409094e346a532c2cf0d11287e38686ea901312dc71747d3863e12420e7cafb1aba073c40441439c5a050c2438421083e1f4a446caff11522b7c0c7887a8beb0d742fa4143828638b457c835d111a2bec141816908fe278441e80a5120522361f2875a907b2bec50f89b2828738b40a184870842107c3e9464b95fe262453244319542115a196c03f0659050e57c864b028638b41ae8d55099e122c23f8c2107ca0d744cc8b5915fe149c545883d00a616b42d28d8f12ca2cb470180ab080e0e5c3ce84310b0520f65078afb15fa30dc1ae852716b22bfc18f883d1516158470180ab1bf61e742f389c9111a2c1c2988b6312160b3c2594c378506171c4818d5902561a1c5c981990b7a30da6aac3e50eb5348e4e1849098432a2c40f81ff120a380a583c2dd1066322a446c1c315fe272414e8bcf0b3612dc691464b95f2050c716835d15f631ec2e38903127e1f4a2fac3e51841087603c87a6828738b457c821d15f238b40a1421d903e0874701896f151607fa10ec35d16b22bfc2678afb160e2bf470b883d0fca0a0c342881f111a192c2d585a51886269470180ab014a25bc1fb89e112062a2c157812b0f4e2cac70f81db0bea0872325c7e515fe) (q (ReplayFast.packedGroup 6 0x31ec48147df8fbe151a0f7c1ef03ee25421d1c4c5082a125a003c92f074624dc00348f187ca0c3c3ad48d38cca2aea45fc4170b850ed61f28903076a021c59348b7863e21ea456c5c706d922060848d9a8bf326242fc891a8feb1fd457d484f881e102453c484980ea11d240ec29b120632c23e2cca516be1c623a6cb030806118457447418c461f021b6c7b106d91cde3bc87768dab100c2628496868738a46a0433d95fe0cf45b983428d6b2c0446989ae87a70f4c57c41d583aa1ed457d4643811a190c07d46698e622fc232cc73114e909a61348afa8bef2bec1418b6a8baf2ad42fb876a8a2f229c519843289471d04621446391a20f941e24443992a2be46528b5f0e2d0bee64087931a62351420885d71b5e35843a682fb1a26213a032c31b00c90c9e5488c20815302a45814145954a22dc16340bf944a1152058c13708c6110a032c0bf01620c9c0a28bf907ce01446d880650faa103c18b88b287f7214c70542158a1613e20a2c0b1017e051202cc21500b10a1e251828707f50c9e05880bf0a2e0c9a23ac13917f50c9e05880bf0faa26a44d38af918561cc40328317064d11ce25c88f0823b04c430440b181622be208dc475023a046c239844f0ca60a7a32ac4b91919193e3338e1c816302c426685b501621024032817f02f61ad219fc9a90cb102de19f80b706750b9e173845a8c2b01dc47945f1893e185227acb03103a2cca270c4a9092d02c658180b1017e10b2213c55114ed0c5e1ad831687932be41418e0e816302c457c42d991a23782164c57f115902c616c80b1083e10841e440b185b201941f0835d079e0f2c16480b1116510963c082a087930f841ae8c608653004c00b8328868f0f3c24f8c44855b0ab41ab42d985b22be2194c42111650bde5ae829a85b32c0c512834712c6207c17b80bf0792109420783e1068e258c5818a25103e107c16c866900a2029419482550c6225644298cb10aea2124439861f069217c42f085ee87931fec1e44425960628941a38963103e0bdc05f842500ca0d7416480a5116510963fd83c99606207c3278bdb183626644ec8c6d0aa10d1e58180bf1b9a2d3c1b08a8b068e103c45f4347969e0d6c1af88b286571f443e2432988122c0c210841f08aa2be442480a5186218c412a803085b32c0c40f8a1285af17a470e4297965e1bd205fc29705ae02fc5dc82d9195a10340bf830e8487320412142d986c22f5c58142d7852e0c6c2668bcd091e05ec18742d58df61b5214bcaf915aa0c6c5a742719522122207fc81f15161154138858d11fe1cda05fc35d15f203fc2048b03144a03fc210841f08122c0c05f894312ae0c6c1f08c61103e21d442480a504aa32c431840ff95f20c6c266848f01fe029445940ff998a019418b40c19242195205fc31b00ca0d742bc80bf018618c418b88b281532a841944065863603fc0328517099a0fbc02880c101fe02a40328ad51772138458182d7052e0b541a382d905e2109c212817b09260cac1e4836117ad0b5e410806501fe02a41f782d70ff62be216bcbb915aa133402880c105ae0b642138af9184a13d42124517881e1f52270c40d195a145c30a43818e522b5427043299606289464140dd81ba0e02193c7fb169e2f5c1af8b0304aa32b214bc329064e124c14b83c889eb0f842668a41169e220429e835f061e0f4c12a804f006213d418188490ab52c2e3948a910e7d016630b8059053d03fe07f8b0b178a2be2585c06518b60512478cab30cdd1b1e0f18cd68ca701dc051451782fe0c3a1c0c0d904250db614d865119ad05163ea89a9134e070c2ee40ff899a194c65c8ca5058a13340328c5b195210b458187d5092a345412187310e7e2a446b0850f134e26a455a8d751ea6367c57c8c9516be02ac5d48d0f109a36dc07f8c2b0fca1f0207fcd75194a0b143c980ad1ada36045848d9f1b5a31a40058885080213345818f291df63adc73c81451e1603fc26682cd11e20a5c67140ff9c5203fc718857f1c9a226207fcd75194a0b143c980ad1ada36045848d9f1b5a31a471480ff1c62006c00f8b610d8e2d0442e836c81ff1a1407f429786be09520a2c2f116060fbc02884cd13d603fc0a28b7108c6116c24e84a30a2e14a45d8829718820e0407940ff87de0144060844f01fe31041678b0a997301943988c5b0faa26a44d38892995323441b08b4f15f1198e5818a250cc6268c28f4c5b899a2b545e6848f02f60c3c5a78af884771cc462d4231847608c430447c592da1f1232ac91d090a164432a4c5d8e5231723e2cacb150e1f1217bc85b05ed024e04982129867035c048499198662642630ca41079e0f2a3c2c62d0f0912560b48494988720dc58844378e3a1f9c235425582fe10da128c25504a20a7a389c71306b12f265be8d44978b014415388b8976b1f6c3df47119e521c4232ac6050ca91d863b08bb50ec52a3e18d8a8e8cd32c0c3348a0b0fe12d46621889280b301dc02c42058c32081430d4b478a3a2c3a594c37f06fa0cea509cb03144a0d245e488d301da17bc17b498b82d22f120f9c1f103e61f5a3decaa11c411c963e687250f7923ae09b829e8cef12bc17c42438f221ed46a240ff81fe030605980c1068d0176084805c842b090c10a465b8cee196a45cc3ef1b1d194e329848e916713345e68437091d01960328af88c2b) (ReplayFast.packedGroup 6 0x23445ac8aff1606207c20a84e3065e123424183e5078a241407c8e3b00f2036402a80db0d1e023c60a8396811313a42758421083e290404a840916062bf407b890519ee01e43fe808d01121af204ac421083e290427480950842107c520832e812b03dc210841f05360a8c1e7890514821024581881f028624142048b03103e2a2c0ff809b15fa01042048b03120a33dc03c881f151607fc3ce8421083e0a6c15183cf1482137427584e309d2103c57d89c314c6092c04a81950ac218a4463899717ba0b746048afe832b24142048b03103e2a2c0ff840f0f3a2bec1258afd008233dc03c83cf0842107c52084dd09d613a404a85610bce1ca414e81951516265c5ee89d915fe0f94540831b0f71065641c83e50d921ee465e4143817e21d443d8afb0952288c4e1803514c6124c2758421083e290457e84091606241467b8079103e2a2c0ff879d079e0f4420789f709ba138c27480950cd615842f38729096e0a7457f8997066e12f426487b9160a2a04557800681ef0f941e5409b960628942c88baa812b2bec5818217057e065404d80950fde06bc2498965028603dc0ec82d305be0772590c29d0b4e284256bcb830bde2d6457f49ff97fe2bfa1a6c34d1a7602b41708d171a2a2d4c69e433595f2010419a40c181822bea0dcc1bb037122d60ae88b4868f0c241a3481d83ce2ce232ac15d0ca90ff612a881c85f70ff417d480982e62022006c00d13fd29c64688a709587214c18f83be957325ec689451f894e147a39bc28f0e6d0cfe39c833e9457266c602446386c2118a058c0b116050fee46283fa8cef0c2c33b4a0591962faa4fbca05160526065618b0289df13bc580445788ae2c02218c431160125c651b8ab8918f231c6bc441d9a122c020a6c41d03f60532233c46715f925063568c828ed31da43b34643859e190a195ca2b06551b1e20686c68f070c744a043858f060e123bdc8d70ef507960f28e0691d30c845ae45ff919617fa407c15f18d90fae1e983ea8fb330f457f453982be05bc55985388e9f007400c81d48c4b008c00f81d48b1f14bc1c945339582149c68345178a5a14640304427972a2c02014cd4915fa0c6c57f8427134e26a401488e90a0e27242c485bf0b1e2be2014cd4915fa109c4d3853306360c9419183b9077a0c7c014427b888e2d140cc421b8bce2cb44108cb480532bf456a87d9051226645818bd31352269c2078aff147219445c68a7b04f61d3c5808a830c4a29fc4b88981011600a435087cb0abe327c63985351442145c4e5883a8053022c2878b0315f6129c09c8ae90916086c0638617006600a416789e48a671cec299442786362bfc21388e718c6203a213c42711a22c02213c42715f114ce4e4831b15fe15442c485bf0b1e2be2213c31b15fe28e46a48afd15aa0c9419183bb084e2b5c2a887d90a662c8415289031aca2eb457d8d0d0ca223cc7158687156a27da6b2cb2102ca2bf456b87e51869343616e883319152c8656b829d055e171c4814ad786362bfc6a48afd0d5e16242df858f95f6010419183b7077a171c2c78903138601e430e890d094e2c0a213cd4915fa2b5418d8aff07761234241842705ba20cc64585330e7615444e485890b7e01042e3890d1205109e241848d06362bfc51c8d4915fa2b541dc83b707760ef421386af0b1216fc590804112f61cc404585331aca2b5a213cafd15aa0c946c182a50f6218c45818d0d084d360e14e82af0b8e240a6a4c31b15fe25546a4877b1601352657e8af918560abc2e3890298e7014c2d5855118e535064628e0a805b0d14016833a9a6f123c5a684989223244457d4cc596062664546899e8e4b1c9457e48fb91f63312692cb2f0629346634086ee97170c7c6694aad955a05a418f84cd091d2ab64298afe8ceb2e2c57e465f8cea197c5564a4d881229322e5c8a90b95344e1fa80ab0789343e0b48afa94fb1ca45468a7c968b00cc5a24bb386362bfa126c44f049a2ec2233c46717660e325a4cafb050604e41348b4903212f0656a88df04762f445e04cff8e522a3453c4509956a1422671caff07c20c0a66bcaa50e3a25fa66ac16909250d8e00b801106c6149c1c84cd389521242663c6b115f933166948afb1a2a1ed46e84cb9897613045d84c05902a3012658ca3919a5131e3918ab5098d32a608783dd02010cfe353833e991b28e45784c838e721202279cb03053e0b4427948f595fa1ca447a42fb85f636da07fcb0112c62c0c5458a251a1233ac07f4c5b888621745e181d498073ab40e44a5f8e52300a3aaca5f0ea9024603c80909887029417b4c419c6a0a7a17bc7d705ed30c658184a707e1161e2c382a087e30fc45814c1b951a23fc5404b7982122de25fdc0870ff92fde54688df17ed13563f484d497f32bf44e4875497e31f743f68358892b133424a48b58d022ab2319cb03027218ca163c85314fd05164298ca280d7051445a82c680b701ac02d8396961335a46c18b0897db28e46ea4be380a616b4181449580ca125457d4b7395f6129c09c890f02d21fd25b5c30f17d91b8614f86171a911b2609d828900821b240c942fb99021e4c6988d451ad61b846fb82fa9667106420b8a408fef1fdc57d4abb8a5e171c63d8be28a3f12a428f4a3385de2fb2509c36101560f3c23149af82d2129c564430195f61a8418048f38b8e))) (q (q (ReplayFast.packedGroup 6 0x219210ec85f184a10242748b030ac60b641fb83e51c7608741e2485f83ce149c1ae84fa8ac7143c545856309f516564e1885e808f011c2ca4c8d8ef60a7263ac2e5018a0e4a638c35d0b653116063844097bb079c57a4bbd929e12644e284cf159d1a2e550868a975b232455b858094e3103c538413f8c562b5410b4129825204fc21087fe973b05e40b887e50d0a0a5a255c35d09552bc63df8b9d08d52a661a581c09337129c0b48496902f2c0c5468999198a0a845de866a84c3266c40b826117b9261657f8853153123be38e87e713090d461a888ef1ba5295e52b8c6e95572bfc4548d2683430a94481419f898a2eb207dc1a1033e03ea501c6b1092d15de51c86bd0f762ad43428acf03ea2bdc2bb8a028e471c8c5b38bd690cb1a14646485b9ba634bc682886489db0f3c62244eb90ba13963a7871b0d450f261e484ed151e2be210dc21b16010f2642d885912ae256427684e509d61ccc18f81e715fa01b463a8c7d0d422aac5d18afb094e2ad434286bd160631c4578429995f201d41e4429185320a4c148828f0df2327c4004d49863e0c6c4d2caff096e134c51c85a513490f2e0b483ca8267176c09985349a833be477f8846995705a46554d1396062a2c4fb449b8622126a10cc01500260862686c42103a131263d88a4e864f23441934bd387022f4c6c249ab960619944d54ba5993a2e94624448395f6057c0ad8a250b1a120a684c3e5020133e6750892f1d45339e4648c5c99c7129c1cb4cd59c7e2bfc44c889d1b1a319a260c35d0982333a639cb0118e62cb265fc2ab06ad32c60858049020d322e283854e990702746454c739042186a636c169086a129c4cc8b0298d70f3c1848ce4976f0f941ad83be90172c04347880b1042122a5a2c73b120d03a608480e886332bfc175831886770e641ca808d15821d7a18cc3190675297e69487b5180928265848dac83272c0c0478193182a339a2fcc9230bf113060148d56897712ec2608b0e872f10241cb42ef898a3164177845a81ef03dc42648778b1621da271c40f1582138c2c0493d976e2c0a453c3631279226e4cc8a5e9133226444d8d051c9508e611a823901f51cde4198cb0864328241908737002a373a3bbca3918d51cde2668b4486c70fbc04582eb06c5104664084108bb7229c45287370bb61dda504c00f002e373a40dcb03103628243f84c63838a1bd21b2c2dd105e0d9457f4c3d92061d6a1cdc0b3018a0e6a604cde715fd30166988d448fe31fc4581465f82ba05940b787390cbd2aae2678aaa81bf2c042e6896f01bd0bb61768b2697ff0d74583459380f2187210ac5931605054e0a9807f04292fee14a8e0885030f141ed8d7e839f2bec1d58281039d174657e87eb0ba12fae6c08d9697b703dc6df4bcd95fe38f43c58de48e1f34ec69e87090e1e2c4214bc6a1052d2c1638d8b04952738a46338ef915fe38f43c58e4b113a2a4a4c5c4cd0616262a500c99914012e8e261831b091d26ce3f3860315cd05260a489b28fe31f845d187f0952739845494adb934e20bc56d47138a1e141439f44db899e125a236c4db0e250b8e16582e280c7018c13d4469899e34da176c2ed08d211b45d84aab9a6e2aac2474bb38cda120a5d6c403092d2eae4688bda84ef151413b880497532c0c1668632974304c400b8dcf0a0a018a488cafb197e21f42548910972b07fc2e68931054112ae29084aa80db1f940364b718ece07d43af4b6795f2289440f88d116ce0f4c1b08b59079e2bfc2ad858d09ce2f625b3c8d106c2333c57c4b5d8b1a02fa5a9c50f0a0a2c04468873e891b056c2f7848c8b43168437d847c9437286c70d4b47812e33e248dc5fb1246246a5a2c7d7091d2ce655f883313f12c1638a8d4b03a928767068bb0906f2a843b98931143a20da572c7e1174212a466a8afa946b12a4267849693b3297425b46078952181a4e8c04701d5059e1928166936b0c7c2e243a389520e8a4c6c4a70da923ee25f84cb161d23de210849e918f1a1414b4579863615e242fc29b0f6234720dec1bd026a0672407c48b018e2ba2406c36117ae2c02268caff07de0bc426847fd92c611522e7c31b0b9d1fbe57f89890ab9037e406807901bd19de032867715f51b465c18ae48ab317ec2ac891a89bb2bf442f8ad50c5e3504580448d8d5226d2241cafb13761b4217ec4b705fa0a821f1c7e50ba10c861908bcc8797131420a8496872f20846ac433793160b7e0328afa85a716b451c84d8801328d4004421793060b1a102c311131500264c6800883bb0b74419827283b30f8c1ab41958a262d1a0a1cafb026a06f43fa410585ba269c40740f99766338a07bcc8111f5036e5d4810515f502c6178858e81372c0c5b88b6701610256580817102fa1214464880c811327644e8853080ab2c0c40f8a250136156a006c421083e290400683f700aa003404480950842107c52084091606207c54584eb09d2103c4b1885910a6255c57f88f700f22fec17b8afb144a081455a8a80801b01542048b031516103c57e82470842240c02a841f148210245818a8b09d613a4667821d0019025604a82a30c62108420f8a4109d6003204ac2a300ea18c2038c4b709a50156210841f148213ac02a82a30c6201d400640558842107c520805512060cba02ac8c909d213ac210841f148201c42048bd90cc6) (ReplayFast.packedGroup 6 0x21740ea8dc492e720d465d884b0baa23ea4b0cd4516fa0b124aec97312c22572504cdc516fa1e4a502c2a7011602ac08349bd944a2b6248aca8b01fa305a1cfc90f122a243c1cf83a500c126e63e08afa80a30144374470b92421c0438549918bd207dc0ef84ec8a832bec5128540930b36b466a47ad8f5a2cba4a2c3f3197d249e0fc8203199515062c6854092232bfc4bd898491f735d46e248a18fca1d7a44dc4af1a451146669845119b915be51c88331141156e57e80550e620e32146c71300b10536095814c850b26dc4dc855a84ff2b44146828504fe0a3c2b7889a858b0b146a28d2b16aa385246ec4e11a6234ac52f8d171c29231e3c88dcb0f6a345a27fc88309fd05de2708176916b398c696489f9cc6351a44cce63113d225e7308d4690bf31a444c485998d23932426cc671131212e6ca8db6869b0d346b64843869a35ba005c34d001502b60568d6c906302b46b7481d815a002a06dc0db10951e4e06d884c8f23036c6b5463f99021e4222acc810f250b16162879085df12a4267849883732e140dc41538d421152090c12102a5005600a82ee8c7b18f457f85ad0c7e26f2408c181132120362938bfe8da32e54580416f82de1b42036c06d15f920266888afc8faf070c590468b82de22d21abc9a906ad13b63458b00825305ec0944309861213b23e7c16d1a190d9641883648f0f2a743e7472f86ba2032246c15d09191016202881c8cab1cd432a472182e2202210cc35f0431197e4d1865e8daf17f439789068293078c0a446bf801e2e8232dc721140913061e784c08af7216446e8a2a8af3214c5cb4577933214222a0cafb0f9a2eca289c3e51bd113fe4428a09112d13861628792880f35d43ba8bea87e31c740b286a70cc219521e6cca516be05da1e4c50f0a0a16021cbc0651a1d03f65378a7311b2235c57e89c90fca2bf402a838c80b7020402d80fc85a71ab43f582d2817713f405d438f8a2613fa1c5c6d715f50de626784c50a29083e107840686af1a04199433f95fe14d45888a2f100d0cee26c86810de2069458a43278d421ac45278afa85231a042a041a383460a4218cc7dd052102fe05f862919ed0c0e1e783110785099651c8c9d060a0a8212bc44f01a630ca129c46909b1091e3ed8cd683e731dc2bd87f480df1e1c03741b5827605a40e286bf094e1fd20bccb9b0c46070c4e482d2820b0f4c4a283c481d7050c227405580aa2c0205dc8fb1662125a031cac51221015602a8b6915f1015602a8731156a02ec0ef806306562be400680eb07ee0cbc316862f184212e454181050ef613544298c2b13761a0c19f865b026604ec5628821196612a40a287e516e1041605d80eb065e0fdc317862d1842143c25c83270c562be400681df00c601543988ab515fe0fbc0328c0d0db61f9434286a116e2041419f865b027606d41e4860904ae094c0bc8b2f05421b640018c22836b2bfc03286a1036a1a143f28bbd153e2b820dac2a110322b146808264820b0194350862d0c5e12e461585ef020a20440da41ed89960d5a0bcc25302f200146078384836b2cbc36c40eb95f202940ef806300aa1cc455a80bb063e07b457c80a501d60abc48140eb863e2be4052832313c2240c3bd8c2b15f2380c1e883cd06ba077c031800d014a0154075810d036a07a435e41b5843a0a7412a8189017e06d2075caf90ef6077c031800d014a0cac02a8731156a03ac0f486bc83db2bfc03285790fae07cc16c862d0c5e23446108327055e1b6c3f286850d422c0c25c829d0a1e2dc4098881310221824562877f163d06d6581872709fa147447d8b31092d03ae1f2835d038602ec10e829d164e09540c4808d017e2c0c3938825071e0e2c1bc868706761d8c16787e90bb603ac43c81b509c1077e4b789631c062be2031cafb0176091c0318303054a18b40ef81ed07ee2be44f089031c06381467b8bfd160603642538b4886072be402a824700c60c0c18c80bb07ee27841f2835d0ef62bec0b480a5001a0a0c61e82af053a06242bd84e886331dec57d8731156a0b6431788d1184213544298c2b16062be45438a830d0604e42538397050604cc488430395f605a405d8aff07de15e402884cd0c560b64316862f11a2308418c8b0316f62be42878c430812129c0a1828307e2031c58b406395f601543988ab501761af40f480630e621a143f28b710ef628e410e89c915ee26a456785770542259450c8b7a80c72bfc1f7857905b218bc4688c2116062dec57c84b90a1e102409c84a7014a0a0c4748cb3018e0c0c0008dcf1386018a181caff0fca272461582af0fae11a41608d5300a60c0a123c0550e622ad405d83270af22bfc3bd884315f20c9c05d83e506ba2bec141800d014a05a42bc83f7187a2bfc4f082af0ef613a4253857b16060624123829c90871b6c35e874903d2250410e483d988a09ea274c83d092d137e476892688ab28e43f288c6864f18b43178326848f179c0f68cf6843b28e470f405580aa26645c68b0280ab02ec02a88d1065e235c46c884308c615e418f832307a62e341928aff160608740528af8843b079c14d8631055e0a740c48455017e12a457d89c30292136c70f405583ce149c39880bb043a079c2938ab50176143c26f8505048e2c0c2bc83f707ca2bfc18883c517fe0f4c7028ceb00f2015471d8afb18f6)) (q (ReplayFast.packedGroup 6 0x1f0c07e821b05691ff655a87291a0e2c0223dcc950f8911e6510883a86a72c1442e414187ca02ac4408f191e362d041a9847908f627443b887fd059e05023bfce31179917161fa8a32855b0fcc1564587992a1e42190cb03103e2a8466e83211302161a0a6c169029a1712027c52f15fe03e417883e1009e33320f6c52d03d91a363948a510d7a19144d241bf96062a8467989650d19016e0df81ad032a016c3bf471b90362bfa0e0c7150e36070243ece8d10f910ee21d87f490fb23e474c8897163e227a380c67319f21c0240dc4b713f60a82380c70118c9140e71e8aff1c6e140a400c35d06c22c2a3fec0ab17e91f6e46c8df286a338cc72383508f1b1f245da477f8736243a3b6cd8b0efe362239ec02300420332393c17102e6323a369c183030a323a321c01900360332303c5b1030e05a457d8b671601173e5808485119516c60c78a8d0aed15ce546872915aa1b7453b878d134630aa281c78b1c21131e4d788ac830f061c0c78a8d0e522be44cc84c70e5e2d620c3c1870b5a2bfa0c3c5030ae62be454f8309030e2a3a2b9cafb00ca2c020c3cb0114e2181c0c345039602063c57f8a8d133214243bd88d91731123e26284031335107e55a86d2866f2f2431f4321891e33742da840f1035070664d81d4831f2be40c781c1015627841fb41c1866e0c840c78af9066e05a447481c086432bec0328b0083830c8420f8dce830f2ab40b484cd00ca1c9c0e08963103e061c19a887d0b2e222454c449b9966190c07a433796022bfc57c88cf0b56158419b4381868621c219bc0ed0a060a72185c30b066d06ce26284150935063e0c78af900a606cc63f8aff0b5a144a0e0c81f12c61db20d9cb0103662be40c780530a2604fa0d9cb0115f22bfc0e081b3001907060328afb072e0e020d9c397103e2a84303898100ca2bec1cb8963103e234433b8aad0c0e31ba0c7cb01103e2be438e81c10ae606cc0c781df0e5e02ac5b483e50b6115ce2e781c11602207c55081df156a28e42b945b1958621ea2b9c0fd133207fc6a7434b8e7a16c42b983d483832c0440f8aa115f22bfc2668065072e2bec63f89630eda1ad40e0840f08120d2c4b2831b15c90d2e63f871d103e2a844c8892712fe2ff20e0c81f15fe13341cb806515f6258c3b68aa10c0e1c9c0c38335132a165c1a581c111de35544cf476d8366063c3b6898b10e51db64c588b719b91c9e0328afb072e19dc55686070ff91b9638e85fb0ee21b922b8c9670f0e15c22f1c8e10bc518663e487db0eda20022e7c5cf15f619b43e68483144a2c0440f8aa115f2148407e850311fe1c9c30c45cf9602207c26283cb0952105469b831f0b9e2bfc4cd8af901fa140c51e88ff127a1dec14e4a3d830e077c51e4cf18bce232c48f8e1c9197179c46589508a072c042f386b50a05126e0b4849a8c9f05cc0c2864e995f2acc6574ccb872e32b24d5cb5b14f90b7e1c082de933b2c0c4ce89aa87033554527840f07011b9e3738a390b4a047a2f1c5e3053920d641a85d490b7216c7404cc59a62258265fc903102d32ce55f8a0c86f32a943b4420f933628e425c820f06f108261048dfc993f1e445be8dca824b04ac0924b998b562e625fbc72915aa2fda526c31b1499320618d8c1685f30c6c17c47bd9ba6227a138cb01119209c228dcb03103e1ef21f4c51b07d20ab2634ce3711692c867188b208d9f372c41a41a5834a063c3674337899a0cda590c85916412d6e46c8b0a94fb12e43ea474b882a1d2a50aca150541205e2048b5a8da7266453e45738ae63ca4369481582e605f40c288168f8701547a94047803a006c22780ab008d066e4288814804f009c0558af8805f261c3e1402795f6009c017819b169a0642017c02b006e160a013c027005e160a633cafb0536270c2fb4c339606118456c4915933224542164a818cde03f454047958df61e525c3cb8718662bf402a8c92945728ac57e4b8795fa2b5245ace11170e22d22eac5d51975312e6b0897289bf137c0e44c4387ca363a619cafd0e62331c57e87e515aa0e343168b0111a20a8c2a74c238f363a3474a4c078b06301c08140138026003c0b68c4884e309c4580414395f6129c0a14395832a0e5260ec4071ac22c2260bc4cd1a6d0ca618d832880a3014c0284c0f850604e42538bff82d230ea345c16502ba26543454b47812e2d1c14f4bfd8fca2bf25f5c4a717d52fd61f28df897d705d45c0430186022bea5d9c6a11b490c063e68300974312a436a4b9787a60f0a395ce330e552e562538d1a82df2bfc4d3882f02d62c0407e816e8aab2ad42aa486595fa1ca44944783956a219226fc4df16010266032878315f5024e04c809291c72bfc51c8cf0846f131411b4815902a238a5baca4116dd2d1e5a3802b0205126e257849a819b03345ba44d195fe0c6c2684b858c7e297c68b48dd9a522372582cb051b892c8670888b5163f34147234b1787ce3072198c04d06611ebe3f586a10f5d1d960a3845a8ce32bec25386708187030c62346e58eca1b943b045c59206171258ac50b1895274608589d095b32c0c2018448953f2c0457e806515f60d741b0873106362f5c6558b02953b1ccc167838c90ef12dc43b869a943727e450d8d3283c307840ed88a08c7f18fc6a28d2b16aa1042539c71d17e928ae02a8cbc938f0a844b289c69433) (ReplayFast.packedGroup 6 0x16e072805b020a1c8a02dcaf901d62b5473c8d9f0eea35d465284e1103a22446d08e290aae03940328e3d15fe1e2c44e857f01560f947948eb715962b4402d8e8d16063bec2478d15058a20c42038dad19a2384474c88b117d204147a983f10ef606040bd817f061e30f43dc82c3199e0a94043831f076a0a7407d810b0222163469d8d730a86372c3818e31179a21f47408c531d2a30bc4238eff03923aac3398cf90f561e243028618830303940328aff00b6131458180eb0b6a0c7c57c8ad51b42067c5168ba1020a123c77d80ab07ca3ca475b8b5f194a1ca46cf8e8d156a0fc40c0836117b20b0c2c68df10ede1b6a0c0caff156a3d4c73c87751aea138440e88911c52155c71e878b113a15fc68a82c51062101c6d68cd11c223a644588be915221f343948a790302179c327860d1d5e314c61788471dfe07247558e951d022f347188703192a1e420c0c9eb0ef62ad454887cd0e5212e44dd858d042221e434b8d0103de1d8a082c0e50f9a1ca402a83e281d7016c262872915f203ac6d08a1312be04140c480e515f23684509866d0e5230a43e6805b0e96060436e88110c5a306c3ae8c85014a000412a41898ae60d9a082c72900b62be40758a1312be263c58140eb87ca2be405580e500ca2bfc19587cd00b61ca40758ab507e226ac3ea8b5b10022e0c3548c190b1a062c4f189eb13d2273c082878d0f7e150c21987e9114a1a5c29a8761094624dc6fa40eb87ca2be405580e500ca2bfc1ae81df158603aa0a0c099061e2d62072cafb01ca12bc0b4805b15f2368456a814100b62bec0b4874b01c9050620f86d5160503965808ab515f605a402d872915f22a444c68b031332245416c881f15a22b2c3358d130fca03943978a270fb62d646808aff0ef60652072c05b15f605a44c68b03122a1f944cc881f1a260b6475b8acb15a23ca47148d1705c21ca457c8d9f1d1a32945af82c51062101c6d680e514de0d8446c88d71ea62d6466789c909a239e471e89050e3e1e2c5c18cd117b2384474c81411df23a343ba8d7505c220744488e290aae0b1441884071b5a21342bf88b117d21f243c48c951d5e1e446298703185e38c46a08bcd0ba505062a387bb031201ac43d405b80b6050458081a987e21f6c0328aff0b6e32320a0cb0115f605a4394805b0fce2cec55a8af90fb605040d4805b15f605a457c8ccb11de1f9c55a80ab036a0cbc18f868c836b2bec2538a9111de1f9c55a8729109e1f4c34641a99606266448a881f0e5e2b445658d1316b22bfc3bd842b032b272438f829d15ae070c2d4859b09a6151c6f789790f9220dc5884145836a1bd20a0cab50e522b5409f8d0705b22bfc6aa8b0280b72be402d8da115aa2da43fe405b80b605040548b0082832c0465284e11a2e0b14418805b1606184477c8d9f0eea35d440e88911c522be45af8f0b0e52245416c8eb71e521cbc5ac8aff1c7a1e2c0728a6f1ea6161c6ef40e595f22c0c16c83e50e521cbc3ad831f199e0f445ac8aff122a02ac16180f313322a3440f866b1a262b2c5688afb02d22f5c4228ceb0b62295c006824b096e28d424b8797086612fc26587f705ba001c1ca405b9c521dd46ba8ca509c220744488af916be2ad478587291b3e039456a8eb71e5205041f28b011522332c57f8e3d0f16016c1b0872f06ba213c77d8f530329016e02d83f115f2039456a8b0119962bfc05583e50e522ad43ad82c3063e05145348bd90b1a37c43f2868514721b9c5b88296828b2be40728ad51602016c0a287231df63d4c1f28ccb15fe1e2c71e8a910e5205047948eb71c521dd46ba8ca509c220744488b5f156a3c2c6cf884f032b32541e683371062377c3c88c9f1a2a1f144cd8ddd181a06ec59a414580b61f34394805507c5016e0728ad515f22c04665872902823adc6cf8f0b00b60d841ae8f53194a138468b82c510622bec58d8b011e521dd46ba881d112238a42ab8bd71df62a546b98dca80b73a3457c80e515aa39e46cf87751aea3294270881d112238a42ab8b0119962bfc3c58e3d113a15fc68b82c51062101c6d68cd11c223a644588afb02d2050c7948eb716be2ad4394814515f2039456a8ccf07a202ac1f280f31d1a39e46cf87751aea3294270881d112238a42ab8b0119962bfc3c58e3d113a15fc68b82c51062101c6d68cd11c223a644588afb02d2050c253872902823adc5af8f0b0812266c25f84cb0072073c7578c9518a61e443558703118638c45e68e811d2a3aac0e4841b1e223c841a58f1d1e1e3bfc77d843d0fea06a402d41459ea632543c887031c622f3443e8e8118a63a543558c8703921f945288bf281cb29cc07240eb8e522ad45488a81134e1f3402a80fd0f82306439284b90bce299c2f0864f0eae03ac651410f8e522ad45488a81134e0fc43e688d112c630a461584b90f821c942f382f50bc2193c3ab814501d71acc3a940e59602367c3ba8d75194a138440e88911c52155c68b82c51062101c6d6884d15f22bec0b48143094e2ad478587291d1a2a4448a8a811e523bec20789a7086a125c52784bf099600e457f8e3d0f1633446b8821b10421ca45488afb094e05a457c8d0711a2258c1f283b706ba0a2c055861b00f20394086810f01d606541cd421b9d6e05044008e79199e384448283d11d32073c4588eaf17d2314c617830d1ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x17a446683eb09d901f64cd81be80e3005457f8b0115f61f34336834904c2120c03e829d0872179c5228e0280c30054030871d16023154038831b151e02641b5836911ee22ca038c07115fe2fb400a4071802a0184580871d18aa063c0558b690fca0fdc38e8abf14ba32cc57f80e50712207c18f807115be261c4ba8a2f13de0414511896d0395039655f8cb313b101c655f8cb314ba3522035c18305ad018600a895b12962b4c4a18953159a255c030831b099a2c04218839706160b7c1904061802a2f040c78abf0e3a2bfc41980e509a614c413b88a501e601ac030840f0b7619f403885fb048e1562030c0151782063c57f8833142e08140b4806113362c044198abf0af62a8440f87851236146c4c0887681cb2bfc4198abf0af62f0438e8afb0f9a19b45128349090603ac4c985e30c022da407a8b3e80d700542698aff106609dc0728a17082a0fa42e183cb077212842568aff10662afc38e84d30a6201ac4f781330ed21d8c15c82cf011a3822082c71d06f103ee7188bcd1d0103ce50389d5026501c657f897b10a601c2075caff1152069440240e5957e1c743f3860311de26cc34a8cd6811307ec092407d919e1e1414e4073863632aa030c4a9092d016e1918bb6809f127425f8496808f0aa40ec4015802a013c3368999151a011c02d8b0101522d9c4de89dd19fe0d74202404f9602018457d8169002a011c02d872915f201cc03e80e515f21ca402d8047002a01f42628acb15aa207c0b48999151a1f243cc860701d6106420b804f02821dec04488390fe2267457284a9063e240c3648dd881d705a42628497190212a457f80890fe103960728561038600043bd8aff009e10645d140e595f21ca402d8047002a2bec03e84c5103e01844cc8a8d0fd615842a386af17b203940068419082e33fc02789dd0ef62b940d089c881cb2bec26285610d5e2f640b48999092e32042548aff0fe21dec4ee89c919fe0a940a6408993be275c6af853080fb05a44cc814f0a5e131428982a7011614ac05583e500961c3403e83e50832114c5b5407d892e01f404582a7015634241f2852b02d214bc2628497095a1284176824d05d208da03ec51f095a04ec176872f0b660e7c0b04073802a2452030cafb091e011a00ac0471606100c02d814f0a5e131457c807302f605fc1878061093200544564073898a16d419183251159005600a842f127d01860bf8b0300b62be419188ac808f2c04023806100ca2bfc3bd807309ce070a039c04700c21f3439485d080c32c0403e804700e62bfc3bd808900e62bfc023806100fa016c57c83e5015615843bd881f13321ca455a872f0fb61e0c34282c313920a745c181dd0b76166c349896480e701cc57c8a9f16b102262b081c280fb2bec02d8af9160626bc57d81690bee22b2030cb0100fa011c0758aff0ef601842b081c280c303ac57f877b00fa207c4cc80611a261ca40238a8d15022abc5538afb02d223f434c87870a6a2c444bc808916b60392044c81f13322be400681870112134c5c587f081d701cc4008b5915f10186023807d01d62bfc3bd80610ac2070a030c72900e603ac57f8061008e2d6c3bd80e481d72be402d831b0132125420588ac80fb2c04023807d00e62c0c0308b5b0ef62be457d872901d62e6c0e18a390b5a27242408681028903ae394804700e62c0c03e806116b61dec072406190022bec253816900b62be429380fd001a104c1458817133626bc50784cb165a290427e84fb01e6018421d40e593921d6203ecaf900b62c0c57f831b0132125420588ac80e72bec023872915f22b5431588fd00fa2c044cc862b15aa1ca45e988d100e6207c006827f0952129c55687f112ba15c203ecaf9008e2bec58184a7160201ce3158ad50e522f4c10b800d05f22bfa023caf901ca36840728af901562c0402d808b054e34246548073015202ec02387231df5011e02d8af9178a2bfc039808b01ca011c2898053054e02ac684811116020cac0758ad100fa32a405480bb1ea61e2c7148e791d6e3c2c6cf8e8d0eea3254045804701560f944408b411e52144c0258ca509c220745e28e3d16be0f344b0883105b61e442638d1480fb19cc67c87ab0b2222a403e40eb80e61f346b140bb81560f94580810d054e380c1ae83f7001a07b41e880d3141e0c8c0fe825501750396394805b15f2039458084c117a5039656a807300b62be45e28aff021e2c02039caf901ca368403987290e5e2be402d807301ca03ec0a18f531b3e3294270881d1a2e0b1441888851c52155c7948afb01560f94580881f1cf2220404582a71a123adc4cc8a8d02d22d7c5e28e8d04be03ac3dc82c301ae035418f8c950f221e3c6d68a931d423a8c349810482872bec05583e51602207c440808b054e34244cc8a8d02d22f1457f80fd1c06149c63885f506ba077c5618501108a035c06a8143020b092c0c940fb96022452072c07315f6016c57c8bc515aa1ca45808bab11a226645468aff00b62be44298a47083a258c40f800d049600a44a7407395f62c0c2538af902d2050c02d8b0101ca144c0b380eb06be0c3c3d8816300e6125c0d687f481d70a9c04580ab1952342457d81690286097c2d983d101ae035428b877c81cb016c57c8ad50e522f4c2998c7080b7016c58040879c522bfc71e878b0419016e02d81a901c9) (q (ReplayFast.packedGroup 6 0xd521cfc6f90dfa1eb205dc0bb030d045e32e89408227074c0898295022e04021cdcc4b1636036a1bcc37914e90e5e4e28546872b130c2018d36871313240a1414d9ca6395445d814d0bd61094588437d9566266454588c90b010de65e88a7a866f0cdc6bd436b87c234fa1b4c10d1af90d9e3f28a5086a31a1451c86f486971ca43f28b3a868f2bfc51c8f1b0b32272c39043378e7a36a2194c61116050c863228552863b2b443fc430d9416353208fc7e50d0a28e408f430b93921bd217fc0651a2d0be62ce82a085e7133c4fe42b19a2a2bec71482f31af6189438a82b085eb358468a8d750f262bec2758716808f132c02342ed8e76239453a42ad898a14a415642e9863e214c1df42e7960612c42208447018e11bc14f42df8aa211ca011c0230dfe1b8216dcb03094a30ca0e0c46105ce0a7a06dcd611a2a18fc6b48afb01b60f7c65d8bc31ac225cc65d8aef0381046674a86431b79045e78c8f1b08e22d0423b8117023109666b082c51ad20f7c06d8973197601a412c42d7863632aa04dc09b09e50b3639887e519b10b0e01b81908573059439a854e84df15b413789f8856b102c166831685531fb43ee8788852f384445a873d0c86354465d411982322c3a149c2cf00a10a3e6b08b191ab60a3c50c41899ac2061c6b48d2915f6345c2088188851f1db45b08c128517261c4b8408981123a0213bca3909b23232130ca390d0a14da126c9990cd1091e101876a839f3c040e742378abe0c52107c189041e20d45b680da843718440e54217936226b210ac82f0972084651c8554841f17540c4420d8d0a28e42d687f30a6d07ee3428a3903f508262d28a1e83f7152428a41899aea35f465d8c3712e5061e22a8b8482ff2adc4648a7a82a739e404340f5863a0c3a075c3e5110102261a8808880fb0bfc150406181d618fa00ac07d16020184581801515fe0e5c16f4015802a01f45808785118a2a4426e8c2081832bec0608a2106b103ce0558b1681d72df460240e59d2a1c9c6de40bb858a2df4075407d80c22c0c00a80bb160217fc03e8afb091e129c3948ab311922a444278ccb129e266c57f831f099e20cc68f80710bf2083c690407d802a2c040328aff017617fc03e806116061ca42db84b9171a32ba05dc0ab01ca02ec03e806116060d7c02d8db306d9039600a837d0177039405d801515662c0467380ab07ca1ee2060cafb0182199c236838a81cb01f40308b03064a0c8c45640bb86ba018458180ab00fa0f6c1f280bb1a1501f600a80ab01ca2c0403e83f700c22c0c0728015160201f466d840919962bfc55f871d063e03cc57d8a39133600e441088c91522077c44684890b9a244c07a40f381ca0054580807d0e3a2e7c02a865b09723062072c0ab002a2afc38e80611606054c6568aff10662c0407285b5099e13144648a9115a22b2c427898f129e334c25380f30ef62bec0bf87cd07e2030429e845702ee25bc25b8b8315c209c2079cafb0f9a1c743338a0d04121e8c1c540e5802a2c040308b0302a632b457f883301562afc38e831f01e62bec4648a910fca213c0728a391336201c1fa818681e70c7c58080611606054c6568aff0156005455f871d0f9a2a445688acb0ef60fc40bf83e5031205cc3338a0d01e633c43d2805310cd062618888c91522115c38e8abf109e0fc457f877b063e12dc0fd89751216245c0bb829d0b1a21e45108a35154a062456f8b110946167c50a41fb95fe12dc18f88331472201a0bfc7b30cb626ea0a9c0ab02fe05ec6a1816915f62c04032801515fe05ec0bf80ab063e0c4448182a511922a441f8877b08ae0a742c683e5061e063c6f885ab02a507c60ca83d483db236c0e584651e15072677f81c883bb38f457f878b113903ee71480fa83b3106c46a41cf88363c4a0e5cc2f11a907266178f12837f3a6c75841b99d3222c20dace991d6106ce40e88908017002c44841a9903a22120d2c00b110906864418884833f3d4c43441959ea621ba0c9c0790a95063e1e98943078906261478246830f06e400a406b82e201aa0a5c91d0e1504860a58120808f14b40234085810a2bf20c0c3e315f905de4658b0082c72e54581414f82b615020a6c293051e22f43bc85eb0c3d05165788afc828714b44a2414194e62bf2094c1f10251036e08680da827707c43e741258c5e1232088c1650ca9043e6348502821b18fc3c8410587ca2812079cabf093503ae0bb8d44815315fc457409987a60f3c5ae40899c521dfa042c7c90fbd01ce47f893c80e32bfc4c4853080c3005458080610e523152030c07102ce01846f6807100e6021400a806100e2063c039816702d202ac41980891476127c1f2875b158625ec60b8544810b305c57f407380e201840b382a70156005418d8aff031e20cc0448903093e02140fe8073147214c2039c3f513122ae4069810080e32c0400a80710e523152038cb0100c22bec5c680a880c32c04038806515f6207c0398099072e133418d801500c201f455080ab07ce2afc37280eb0f8e0c84079857519ba08544c086650c3e0e24439858b0872292c2f388d30bde000419485f081e70c6c56188f7182d03ae04c867708420d1a038c01500c22c04038807d956e339a038caff160200540c7807117da05a457f8833015626642628415036626d41d18a390a8a2aac03e84311246) (ReplayFast.packedGroup 6 0x862114caff15f2171c581831b0452270c3d482e284532c0c253831b092108661e583c881672be457e80c716060f7456a8b530e721ccc58088d11616258c2878283104202cc16580c516561e8410c8af905062bf40638ad516060f7458088d116162d4c39989630a1e208459587a10596129c1d389c30b2a08a411583f306360f2a1f9cc5f07c231d210ccaff15b613941f2821901160e4c115859487bb2c0c2538139188a2ba21d3c5c715f1094657c8b030b8e1ec205dcca516be02ea10cc0750431054e57f878b1c7a38a47468cd102a606e2037c2af0cfe01bc48140a3874e028c498870e838f1e84109850f0e6629ea051c3a70855020629e8cc31afd01a669e8d3b038e01a4312874f03aa113c44083f300ee2204189808107ba028c1288b0e86a735841a9455394c21f5a1a9cdbd06a613f228bc31f0a2d12a64798d36889b03f44cc851683e707cc57d42bf99e6113425482be819b28e43508ac50ad20992048cb011082033449181ff1046143c048402f95a228fc55e802e8a9f2ad432c4049889e0124603454595162f6462b45438e622ad44688ad506f1150614482830a81005600a8af889630b1469487b50961150661f8afa8a7701ec012830e8a6f2bbc64445339aba300a28bcb031516289428b451b864624fa28bcb03103e295a28ac32b0d4208da1c0c63f14d636d46b08381082106ce0d981a90eea3584056446785060c8c01d893b01c2240c4e180371b9103a605580e88877019469442c395f60a0c01d82c301c1109e085803b05062f9407083d31655105e35084168843010457d82830a2a31da20bc6b118210fbe57e8acb0fa230fa1d3c92b125a3222071c0770212038a134cafb094e09a21cfcb5f19be329410782fb070300546944363807e24ec1b141639d1a15f4601828f0701031e5bd80c702c5005600a8afc86cb1f94567436395f60a0c01f89d2866f104c210841680072bf40018a4315f60cdc58184a708122c044b187e50e3a2b5407e8a910f76156c515874318e6280a19bcafd16020b62193cd7b0da60cda076c40915fa1f94193855a80bb2a7402e400395fa119c3508afb0d620e7c6aa839f0a2e2bf423386a115f623a445383ef06c61ab435786b10116149c5818b0101da207c55086b5084e27244c9899505ba0d9433583931bae183c17b8631074e000c21d439f873e2bf423386b10d422bec0148816873f2bfc57e846716062c0446786b513910e2e57d839f0715119e57e846715a90e7e2af8931073d119e28d8afd08ce015228bcafd0a6614dc5818409094e14ec28b831f1389145e57e853b0a6e2c0c204832716022bf457f897b0a2d14ee57e8ad515fa146c23380548a6f2bf45fb45338a362bf457d86a10f9a0514394452d821e3414708451b8fca2bf228bcad500aa29fa28acb4d032112060cf848107a9144e055853a88ef2c74746847689fb370427dc3f11b1a36f2279c2cf0d2113b62c28b00878304e40c840f5878203d429e44eb8c1a31946ce449b96e2126a272c96309bb237c615857889a7014c2d68af289a30c7c429853c86532bfc3c582c9010e2a8c19444cb95fe28e441985cf121216942984073920a2c0440f8a91148a31bc2f3885500e62e0a25fc097032101f6324807c88ef12fc0b98118837f39e458088ed037e314c43f8be708ed131e3018ab7104d06d664a82fa82333a3473c8b01154606d408c87aa898b08f43ff44c18c22104a25fce7916422c74072ce7916022a8c0da80e50c190b5657d85910df62a5c16a44b19c2a10d2257cb03094e04e441e8ae885ab0b5457d4369994a237469487c506d22db46da42d58b220b5224dc4b70d3621e42d28cfc85272de41498b2481ff2c0446886630bde03fa24acda3184606fa173c2e7143903c673c80f1160112367508ea30ce633e43c48939126628c4712448997b22f5a20fc8d911ae08721bacb2107d62fa4461819f06ea0654209841f19e90d4e39e86d308620d4a241cdbd08622172194cc531b7a120a0f8c3eb1d2a2a8c5f4857d0852072423b81f11e1611941944473989a236c0cf847306e9120e74a857d0d5611da240c413032907c60ec81f088ef313446d819f07aa11ce0ca84398826105c21c8b1283e3067c20981f088df32ec272843488db314c21eccf5082510ee093829e81e32a8c0da828f01e110e63088efa834b210c0d2441980c2210a011c4191085007e09b801f0036118401144358d9e175447d884a88631cf43218d50885f232448d882686a316b41a8441f98a62a8c0da828f083d0fc6395885a87d30fa465383f088571c3c49a8c88811338f4044442598c61ba2210c4651e162c4a182c69d171e0c120a5c4850e0e052a20fc72b10b63a521e6c78b0799106e3c58dbc841f358410780da829b1c9c369814c8047006c00f80228573057415c421582be05ac10a406188aa01840c3441991ba138466244179e461c42209cf210e2110167198858833f3ca40cf41b99ae206e21f8c89903710fae2bf81b887d32264457410d821a1e3a1f1cdcb0f1d0f366e98e828797103c24843bf95aa0efa15dc28905750ed657c8ac5150a2404254890c841f0ed4107406380c62be21cdc3b507350bce26182f282ab282407b412182aa04820a7c15f029d0ed605d88c683bb10040ee43a389fe077208acd61022a2f0c5ed4337866e))) (q (q (ReplayFast.packedGroup 6 0x28dc18e40bf817e02ac57c40bf81c22be408380e3160203f47018da107ee2e3408e83d3063e2c0c4d189a1017d038e08380e115f2038c536811d960203f47018da107ee2e341e98516820f038457c8afb11e60fda080c1930f4103be0f28c3c81c72bf43508aff0b7e2bf43f2816f1921038657e8aff0052032c57d86a101c20abc2df87e502de30d2070caf90156038424f8af916022bf456a80cb15fe038c14d83fb0b8a0b1a071c0750c81038657c81e700522bec291841505460044192835d15ea03841f28c6081c32c0457e86a101fe198c0b587e5186903760148afb15fa1cc40658ad50fca1f02065c02b0e622bf2063c08b0f6e22b2015cab5005503160f1811c807b042c01e402b92aa256c0158a7515fa18b431784b881732c741a9402b95fa0152014cafd00562c0401485431605010e1228077038d00a6253802b008600a43f28ad5156a196439880b8816705640ab8bfa811f117c230406f8ef60b7a031c057109100ae5808af9001a2b54021802b0fca1cc455a86cd00c61f9456a8029094e27142ad406396062a2c30e80cb1502076c4e48b8880872344580402b80de2b540158731156a29ec4688b0080570f9457c80ab00de2b54014850f0d7a022c0638b03094e2c044688a91050602cc2e38139050e1f94021805315f21af40638b0316022a4409c85c701660a0c468808b0a1e02ac56a802b00b2185c39981e3042601e403b829f011e258c031803501a21944684800101c5018e57c8063018a2c0c09c8ba9082e319c0a286c508f9031658181390506129c06e840b0c662ba4410809703221a843e086b9028a2564070404381261ec4245810100020d6c04e896300861ccc5ab821300f201dc0778d8f0b060aac08580c4808704e4141808b00b2182423a810b00f2041c40582250086088a080c1390506194402c86090b2a042c1108106818b031422740ef95aa2d145fc40e3920e2fe2070c6cb10e9037609c8283094e270c633819d0d42073423e408f80562be45818139050602cc30b821300ee0a7c02c81e30e66014c0778233160604e457c8283042601e42e388d1094e022c1f28ad512c6023c47482f70f620c3c46082eb0086202a047cb0302722be42e384a7015627fc0708aff14722be414183b301ba2c1c298894d13ca1f0404740e181c20d6c641863281c30a6c01a80e0808724941ce402b80a62c0c57c81390b8e0a0c253802900c600ec021802b19821ec40ce86a1024a270c00082531869031e5458b00818b2c0c25381350e7e143c173844681730f2c15c89a718562792037c68506ba00a41f28af901562c044e080030506031403788d103ce149c5c6808b0bea02e42b18b03083a207c2c983ad0c8e109c14f40c58e622ad4450409382ea02d4531406f95aa231457c800303ce0a0c01489690762003403784a717ba1414677847519c62714112822f01a62cac3aa810080df2be4006896915aa23140148b0319d62a2c3ce891f1a6e133c0378aff02de244432f84dc80df2be4006802915aa015437989990af61cec2a88d3713920bcc17c402980de00a435e406f8e620c6c18f8af900521f94037800315aa1eec59d8771134a251c4a6873f0e8a32f2037c06300521f9418d8aff147201bc15289030646270c0f581db0c5a05ac0ad816500521a143f28093011a0c6c57f8311063e2b543dd84d5156a0314481812b0646270c57c828306362bfc1de83b9064a18c43e08b010c3a258c58180e3018e2c0c253873f16a6203a071cb7b03e61afc5a340c5849a1cfc29f850f04f2103c618882116022ad44b18a87018901be03787bb042a2ad40fa821d139226a419d40c582660ed2037c31b15fe0ef41db83bb063e018c57c80290fca2b5455a873100de2ae42fd89190aba12dc33c8bb30ece119c14180e304b60c544e4819b035901be57c8731156a2b543f283bd077603144e48129071a30ac4f0806e825304a42a18b00825304a44688b0082532c0c20184a700c603144e480290e622ad456a87e5011a0c6c1de83b707760ee418f854f14f6143c1c6814502520aec16e83910a5204fa0d6cb0306821d3209fcddb15d104a63f28aff129a30ac2ae82070ece2dc42928314818b02341dd83b9088a0c6c1de83b715f22b5455a873111ce2c040658b03094e100c0b78a7b0a1e122c2d780c5161a2ba2065c9a11b71024e18d80630bfa2bfc4c1831f05a6302410e406380c62c02033c28302d2193462040638e622ad456a88d100ce0de4581854f081e018c4cd813f1801018e1f28af90156234456a80670a9e103c3988ab514f6143c1bc8b03094e005409c8441104205a41418c3b15d20f74075829f121e2dcc0de8093096a019415c89a700f2034457f8c2b164e258c4298a7f011a018c443854b024a29f2033c0cb15f20a0c0338af9001a04fc6408afe80cf2da4052863103be2ab416c8b03018e04e45268ce300c62bfc4558067015603ac5818169053e04a465f40cb82ce2be205ecaf91606042c0848cb90a161d32059cb0301662be457e8251170e17dc192840b081a29045318053094e04e41418035033a02f43538493145206b437f8d18817b02cc1288b0315fa102456a82a3081e141c33440b384522bf458183dd15aa2d4c39c8b0111a2129c3bd84e50aa20f9404582a3005202cc22480bd01960e4c1398ac10f52) (ReplayFast.packedGroup 6 0x9cc34381e50ca203bc4e181d084e72c0400a8aff15fa23643bd89c9147209cc3f286e884e72c0457e800315f202ac1978463075e23641b08aff0ef616ac14e82af01dd098e5808afd081e2a4413183610a11098e5808afd00060f9457c8263102a0d2c20680ee84c72c0457e8729081e32bc1f28aff181a1dec51c8a9104e60b741cc83911582138c46c89c904ea05c4131427595fe005457e8b01081e28e41668af900060f9405583c5120a0ba412c8b03081a03ba139c40f04222bfa137cafd002a1bac3d186ee84c72bf400a87e50499096e00a8d2915f232543e2425995fe28e45808a9115fa207c2b08b6517b216ac38d425380523ada128c4a506221262127cd15082109363428dba80bb0174676424b95f60a0c0958c2c84270914109423b95062aa453d423385121742117ce3d1c52054c23b822997d208a2115c8c3045508a64618228845710f40b1422988da058a0d6c8c9035a08ea112c4d315f105462658176824723244c484c68167054409180b2833f144c57c40038e52000c5e9416382c600340cf422392c62e5a110c2b1068508662598af881eb03d4580420f956a10ba104c01504b1081e55d8af880cf019c57d41ff85862be2017c7e9005d00f601e8af883fb0e6c0c9416f881e05ba049c325012507d61ad851a83d7269c29c41e789f602220efc4fd0111076e33f8c3f039b1b1418a41c78b4a2e720decb0909fe2612065c0cb07f506de4f182c0835b2ac43f28acb0dda1a240a5419d81562be20cdcd150961065657e87cd086d064e6948719041d058e0b183d4815f02bc57d87e50e6202ac5b78ad501961f020b7c4cf093102be0b780af00520d845ba8b0115fa1cc4612416f86220d7c1ad889a82c7065400641598e7636620abc73b11b21cfa09dcefb03e104d64768e01092a10a423981c91e1607b42328480823b27b45f186e881eb1fac39886a106362be43fd85a1060a01e4581899915160a4427a82a10be60a742d3813a80f304ec31d81350d421cc409d85a70ba204743f589290ba20a24350883f15f22d641ad831b0ff617042f987af156a1a1436b85fd0bbe01e454d86c10d8609243d081e314822dd407a83d304dd047608e829c827f1a8433a8759023a070a09dc6a1177d04d6350831b07c22f8c5df411d89ae1a0435d85de81ff130c17884610ec903f635d86f481db0c3c67040dd86921222066c6a10fd616b44df8a390fc61bb45e7800905a60cac2db877b04ee15445ec81c30ba217cc36186c1054212dc40c882910e625ac6bb8698817f36f458e87771c7d029658083e107862f7c48281fe8093007400d80ab0091013e57d803b169100ae58088190bb209d44b585cc801b2c0457c835d001a03341f280dd005600542828409014a02fc57e8731156a1d6c61e83d113c205ec0988825071e2bd430486870a3a013c0558bb10502093c3b18767011a1f9c593400d819a25bc01580a501fa2c0c5458b69001a0f9440f80dd0eb630f44228ceb063e27840bd844d13322bec125828309d1033606e8e02805700ac57e405583160b02015c0bf0fca1cc407f8b0308122be455a811d026a1a1436d8b7101da2bfc0b78a390056380c1ae80ab07ca2c041e98ac301fa01545688acb14b229b42ed811f19b203345708cc71392125c0f08c7280ab03fc57c802b160203f405583f71c060f4c09a80ed15fe28e40b780bf0fca1cc402a86851606102455a855b0f82324c4e48afb054a07842538903092e04c463987f514b6082408f402b8fca1cc456a802a81db03fc57c8b0318fe2b54076413581fe2c0c57c8505026a2b541ae84ab13c20f943ad413581fe2c0c2828af9026a1cc43f2802a826b0d7425589e107ca1d6a099cafb02da04a2015c02b005226e208ecaf90622355a07fc0ff0622355c57c40ff95f2047463f8aff147204cc18f80ff15fa2be408e8b0118fe2bfc40f8a8b01fa02fc3f28731156a02ac09d8e0307ca077c42287a719d604d458080fd19d60d7457f8a8b15fa1f943988ab50b56169409f81570b4a16ac1ae87e5056619e457381e11c4e023429084d282af12dc150887b1402098c27686a5066a265c2ae84450b2e02341fc88a10bda19fc3718ad10c52038a09ac135096e10cc43d8263054206dc34286ea827f244c5738484827704cc18f8afd15f2047463f8aff017e1f943988ab50b5a04d457f8b0101fa02fc39881df19d612dc19087d8826b19e413e413395f204741ae83e50eb5047607f802915f503fe5808afd017e1f943988a8b0a9a1eec4cc805505b207d457c818101fe31fc57f40ff8d0a1a843f28a3917662e9428883150d76271a05fcaf9015602fc57d813301fe266408e412f9516266440f8a25129e0c94191836d1b2225f2093c57d0f36058a05fcaf9027e0d740ab813f06362bfc507831f01fe2c0457c881f026a2a2c07e8133017e26640b68127027617d470181df101a211467583ad0496305426d812f184e159a0abc90300ea07f209dc31b15fe03fc05f899902761a1c199413f95f202ac09983f6826b2c040068af882672c0457e80ff15aa2452094caf915f60a0c2574107848634a46cf8411086903fe5c68b0281c72bf439887e50719000e0018af8817f02fc57c80e306363732071cb8d16062bf457c80bf00522bec5808a8b06ba2fbc18480ff02b605ac64b40e19566)) (q (ReplayFast.packedGroup 6 0x36847148b1d1b7a1f9477d8afd0d4228e427581f080572bf456887ed11e9008e5808a9112a22bec57e832b0f9a1a843368cf712d60e2c13f400b801a2bfc51c8af9160200ac46888c906c2097c59b88d9002a2bf446b89c900462bfc00582b300e62f3c297808b033e0894532400b80462c04015836111ae236457c8a1311a2097c1f28b3715fe0ba44828e29002a2bf44e4872904a6367c694800b00462c04015836115f223441f288f30eb5002e6ba8ab50eea1f940058557192a061c20c808515fa00543f28d7515f22d7c57f83690b5a289c627863d0c8a38643a38856810b30741eb8cbb159e2c0446483e506c22bf40428c0d0889021673c808715fe1e2c71e889d1602183471488c91d1a2c746de8259027500ae57c802b00523682039cafd0e522ad41b34061802a34a46cf8afd03620bea015c02316022bf457f8af9000602ac0158117102a129c201806102ee0c7c5c187d3054a2edc4e140618046205420184a715fa0d2c08b82b3030a05f40b98b01152207440518af9000602ac5858aff0ef628e41f2805b181a14bc0f28061002a2bfc66387a9044a0864279843280c32e0424b832508b20e4c666812d00c2014c2d58c07053a042c2f38dab12a1018600a867b030a05f451c8afd15f209bc3828b2f0fe900ae0118af901562bfc1f2802b063e134417487a917021144039402b95fa2c04548802303a22bfc0b281b502a23a340518e790f1638f47148b0b15a22b2c0158061010a2c746de8d9f002a34a40d28557113a210c51c872904a62be4390860d192a1f141f18dad010e07c45eb8efa82ef2bf43948b01195e273c1be88150806129c00a834b152207445858acb15a22bfc51c81ef0bce05dc10382a518f6240a103c91d1242271469b8ca108960cfc1fa8b01044632d4410844883df2bf43948b01195e2acc57f877b002a28e44e484b9194216ac4718a89041622941ac84a283cb0ba43d487d280e7129c039415196022a4457e872915fe32bc0a8822e836b2bfc011816515fa2c0454881d1014639e43c58e3d1c522c2c5688acb005601840428b1d1b7a367c00a8d29034a155c44e88430e5206d40f28aff00462bf45808b0b03de2bfc0118afd0d7a2c0457c800301560f9402d8c0d15fa2c040018af90b8e081c47989c317d614f4228807283cb25442f3825b07c636b404381e5195e08be4d484b91706238a0f2c02315fa2c0454881d115f225442f381e508063a8c0558aff1472094c73c8e8d07ca07c41178efb0e420bf2117cb010ef6215425c827483df2bf45658ad114721ca46578485029627ac2d2826e80e72c0c03941b595fa1af45808a9100462be422b850107ca30342c7845308b212a20b2cafd16022a4457c84b708ae14040f786bd07ca30342c7845308b212a2051caff16021dec00a8a3915222bf42d682d3038614c43228c0b13920a745c18a1104e62f3c4718a5510da21ac3684061802a34a4030402b960234ec69e8add01461c244a885e9191212dc0158da6810b2bf45808a9100462be404284570a0207bc35e83e5181a163c2298459095102161178afd16022be457f872916be05940ad825d04c62bf40118af916be07a40da80230806129c1528afd15fe005457c8cc70d4231f43e98903025602143fa41b5836a2bf457f8015147216b46e3864513ea14c20dacca50fca06d2131c4891605097658085e715fa2c2c5658ad10e52367c00a8d291816299c65287b30f4a325417d8d17156a1a143b58d25062a1dcc44a855e845f2c045488afd045e26a4284422f95fe2c043bd8015043a2bf20f2caff16021dec57e8b03102a158425b8b8311c60a720dacd9f002a34a44328d17036907464f889e90b01008e5808a9115fa1ca41298d9f002a34a457c8aff1e161dec13181d116162b445658023198e1a843d1850d13921ecc3cc8d17054a179c53382e112a207bc0518c05034a0e1c6d681dd03ca26645818efb094e0e5c3e98903068e04ac3fa80851cf2021c489822e83cb2bf458081d115221422042c0850b5a191438289a4810b2be400a8d291a2e2bf45808b0b15a22b2c54885e712a2028c5af8d9f194a325417d402395fa2c040e88a910a122bf458081d116162b2c5688aff0ef6005451c89a90046266458184a713522bf4580826315f2000c0558aff063e1f4c5c182a5176e270a011c0230b5a1fac0e18dc7010a279c5e38b9116c618dc3228620804726a45808aff0ef628e4548802310661c8400a8a3915fa1f94342821d16720c5412e85ce804700546948ca511ba069401189991df62c0c4d48afd160207441318af9000602ac57f877b14723c2c1298e791b3e1e2c71e8e8d1b420f9402d8c0d1c52155c44e827715fe2bf45808b0b15962b4451c8a910a0209f42f38951126e24bc49981e484fb2bfc00a89a916021dec10e8afc84ef3a841648be90fca08744ed8acf054a014c4e18c0701262cd4085829b0d6e04b44618163082633d46298aa3010e36b42038239098909d6580831f10aa0ba411187a90fa6129c28f8b0311a6292a139cafd16022c2c5658ad115fe1dec00a8a390b5a0b4c0e18531010a191429a8c0b17062e420f2cafd002a1f9471241d196022bf457f801503a226a420f41d195fe2c043bd801515fa23644e48a39059a2c0457c8afd000602ac1978323064a118c1d7836104c6) (ReplayFast.packedGroup 6 0x33e433985151c7d096e00680dc800300340004177801a05da0abc00d02ad08ee006823a84b300340f84135801a04d2030c00d00c106b600681ac808700340214253801a1512121c00d065106fe00681be845f00341ba4229801a322a112c00d06f9088600682ec8437003415c417f801a05fa10cc00d0aed084e0068bac841700342a74207801a14220f5c00d03d50806006858083df003458541ed801a10b20f2c00d18a9077e0068b3c83bb00345eb41db801a1f520e9c00d0cdd07460068a78839f003453d4035806a2be20e4c3e91601071e0a28c52836b11ec57c41b18c7e0bfc0c341a396be32941ef87c50876345a092cc4d11b610e40b14115822a060c0924115992a32946948443022a32da0cfc29707d505ae35087e5193901b60ad816b0c5a01b2033cafb121e019a0cdcea10f5618341b7802d0dee0c1a0c2c8dd05fe0b120c0c1c9043613040b14179839e104a053c0a7188d05c61148145892a2c0209fcd7505ea04fa05ccd6114d611bc05c413f9c5235846bd8431044104ee3ba8cbb0f6a36d2099cd6102aa07f458e848303bd03d61f38d6681b3066c57d40cb880614bc07f40a594721dec0328731027d027e0e180f480e71cc43ea85dd0b72188c25c402b95aa2dba001ce7900ca34a43da8d15048606946cf824f05c220c41f18dad08021a8457c8003152200ac180832b1d6e31ac547831b01560f9c1438e2906c20f64111884d013e3a3460680a102e214042f48aed014a2bac30689510d7a204c1648935125a08041c480b117d20c647858c95162228c403c839f164201ca050c6a1152200ac3e6832b15f2000c547836107ce0c6c05582230142206413685cd0ea224ac1c540a186020a84050840f0a11028618d86a100ca0b541778364813f0cac18087cd00562a443508ab304e2213c16a84f114420bbc3a4875112a20d645f881a2812f004c17b407780ca1a841c48073811602ac74680730d6e074c14a8cb080e7230c0b1841319ea314c55184770f561c0471f807301e501be56a8da115f1017640f89c319ba1f82013cb75081a0942000c8c9156631741be8b0315f22bec1418139094e051457483dd0276110403a8b7304f6331c4e1805d0002028404f80cb02f2009a02ec8c91566317457c837d16062bec0a28075094e04e4220828302760f7413d80cb1386027c050800115d2017442a85510eb2009a02ec37d16062bec25388c91566317409c844115f2051403a828302760f7413d89c3013e02840008b7315d2017403785ab0aa21f944f2406f9146032c4198a39004e1fac2fc869080bb23245598c5d15f20df451c873700ba1dec4648ab318ba0df45818af90b5601bc2a8854905da1c4c2078097198e1a8403b8afa812f1dec2d5855100de15240298af90e6e20ac621405d87ca15bc56f80ab00922c0c57d82830272129c474805d028a2ba41ee8441026601d414f829b012e02840c880d91571009e05583e5078e009c06c84bf053d05de4648ab318ba0df45818af9198e1a844e485f704d22bec152854902ae1ec459181390a1e04ec0944077825201dc0a241659df62c0c0e481ed066e058a0a8ca39038d053e6b084350171048e55a87311366048a083c7b5020d052e1898ae281532c84054414582720a0c63c8474827701dc10940e59d1a0392048ce5510c6395443080908203188c1198100825b0fac65380a8824b34a4221853710b9045e57d848f1605030657c8c0f1605028e7468aff06860f3474a8532812b2bf4350872d15fa1f940ed40859df2314c1ff8f0b16063be4308822a80e716b43f5847c80d73a3471e850308ee0fac114406193e62cf2011cafd0fd6070c404400b9602367c57e80151a522be457f8b5f00162bec68a87b5004623241b088d711b223445b3825f07ca2cdc17480610cc2154c64a8ca505f601ca030caf91602008c468836104be2cdc57f83e505d224140058afb14262a4457e87cd0d420c04278806b158d008e0058afb09ce005457e800b06022bfc58080230bd212dc64a85e71a522bec68a8d9f0f6a2be45af8b8300c2053c2d581250b6e329417d807314722b7a030cb010046179c57f877b0539008e64a802315fe002c57d8afd0e522c04548832b005601843308b830cda25441808095040212dc04280a300162bf4394808506022bfc10084b71602258c06085a500e628e456f40c1802a2bf4005830115fe080425b8afb0f6a345457c8b5f1602367c6948485054201cc13382fb0aba18dc65240a397c216ac092807314722b7a04acaff16021dec0118aff17062c04548895100162bec0158afd065600543da83011a2a2be45af8d9f1a52154c14e8ca5029e16ac092858d05f601cc242814b0b95021657e8afb0f9a00543da8d1515f22d7c6cf8d2905f6060431a8ca480c3254457e8afb0f9a1a841808b0109e21d4c1c5896b1a71008e5808a9100162bf4011808515f22d7c005802315fe2c0457e8a9112a22bec01580151a2a1ed419587cd0d42258c5dd8c9500c201cc04a80c1123e1f74132408584da1f9457f8b0115fa002c57d80151a5234546cf87b515221ca43e686a115f22d7c0a289290c46329464a82fb00e6115c13240739cf2367c00a800b15f634541708a5f0f6a34a44218afd001a093c1f18dad0a0638f475b8af9005606940ee8b0106560c0457f878b1d1a)))) (q (q (ReplayFast.packedGroup 6 0x331c57e8ab50e62074c207813900aa269c46c89c880ab1c4c09486150db501266b0800d1a2e18fc57d8d9f03122c6c21a4033801a2bec58184a715fa1cc420180330d5a1abc501844b15d21c4c5ec8b00808b2be41e7806c80672be457e80ab001a045c3f28b0315f604e4253828300922f9401d80330ce2330403a819102da240c4e1804503ea02742b286850629012657c8ab515fa1cc40068afb00722c040e989a9022e038c3f28b0302720a0c02481cf0a1e1d3430a87ba80932f640c581b6807f2be46b08c9516be329407b811480732c0457c800b15fa0f9c0558a91063600543f2800d15f61cc455a832f044607442078d37099e00e441086db0d0a269c4d48cb503c2272414e874300aa3862006caf91b3e2bf46ba80b9194a2d7c580800d007e2bfc0c280651a5232540da813b032500fe57c80b91aea00fc00a8d61009229ac64a80ba80932be401f801515fa003458080b916be32946cf8cbb192a036c0248731156a2a2c34f803d13320742024c0c102a21a8a01fcafd1602061c0248d7514d6358401f800a80932be405c8ca51b3e00345af8cbb0eea32540c9400d95fa2c043988ab5001a2c0c024831b15fe198c01e81de80932be40068b0316022bf43988ab501560cbc0ef400d95f202e457e8029001a2bfc1f38b0100921cc455a86db01121f9418d80ab151e0cbc1ad8099012e026c03a8057081e0f2423a409b95f200a4547835b0636129c04b8283177a01d402b83850f41026657c8b011aea02e465284e10366367c57e800d15fe06144188c1d1b5a100442f8e791c7e043c09680291d6e1cc455a80ab06360cbc0ef8efb17d231ac714806501121ed46948b5f049e053c0a28c5302ca380464a813e81132be458080650d421f9418d80ab0e622ad45488929065e213c0e886bd03be269c4d481e91df60a74050818b08d20b02006cb0115fa0034005803f805207c2006cc9515f22bf404c803f1df600a475b8b011b3e02e465284e11ac202b4006818709fe30746d6885f1cf202247148b21025a2fa435087e5176634a414380ab16be1cc455a8d750f8a276c3428151147207c40298b710c1a38f4099814504b2314c746816507ca34d40fd84f71c02301c6a4813f017a34da04ccafd001a05740ad815f043902260148da115f100fe34f8b0115fa1cc455a81df007b2be4055846317b2215404c400d95f22c0457e80ab0e622ad4006825b03be215404c8462801b2be405c80ab01d62be477d8ab515fa1cc401480b91602003401e878b1cf2019471e8e29163a36f46ba8ca509c206cc6cf8557113a123c7858139094e0a0c5ff8d61015a3adc5a08119183a36b4281812d02e100f657c8169094e04e414183cf0622284c01f84b503be03a448782d1065a03240cb843f0a1e213a006caf915fa1f945808d6100ca367c05c8ca509c202b468a82c5074639e460e8dad0a0604b471e802901562d7c75b8731156a35d434286bd02a22dc40468599192a35cc3c980dd079e284c01e81df0d463bec42e8be9011237040068c5302ca05cc04d8f0a81bb2be457e8b011ac201946cf80b9194a138405683a31cf230746d68503025a38f45af80291d6e35d47148133028a314c3558af91c7a38a458e8afd005202ac75b87311b3e0f94593810b0f561a8c42e834309be03740b281e51d19065657c8afd0052368204dcaf9080600a40558eb70e6238041f2888106860f3c0158a13094a00f438981ed013505ce57c802901563adc0928e0107ca0c0c1a1411995f2325405d40b98232083457c8b0115fa2ad439880b915fe0c6c3fd81de82332bf4580806501722bfc39885b704b502e65808d7508aa06cc57e8d9f02321a9c05c81190d062bf40ca87e70e622ad431c875e81732bfc71f81b1106230746d6840119aa05cc05c419595fa046435387e70e6211ac08886bb06a1046657e81190b6e115457e81190d52189c0ca8d61015a2c046cf8aff1c7e06c40de80b882332c046ba845503662bf46cf811903ce2c043bd85c10539079e57f8e3f036220c460e8dad0802335405c817395fa18e435e40b995f22bf4014831b169e06745b78e291b3e115458081b1106230746d68cd10e6201941f78d291df62c0c73c87e71d6e35d42ee819512922b446b08a6b052e123432b8e8d00de096478580b9072a093a08cc6a115f903965818139183d014608c817301c900a6014805083b323a457c417995f61a84071405195f62c043508ad511a2014206ec1e709be21c40ec842302f2058a00ec021003a2c0c16882da80db2be41b18afa80a31cc410d806d0d9a08a2006c41b080a14b40a24003801a28e403286a10e621ddc34287e504c201442d580dd1df62be405583e70472301c398831b0eb60f0c1ad80d701a60d7c45c8097044e000c3d041f194720c6c03286a115f22ad43988ba50d0a1f941308bb307c22dc444580ab0606088c5634073801a01ca050c00d000501de00680a080df003403286a106360d6c1af836115f22ee45eb87e5160601bc0838d151386172462482c100a6024a037cad515f20d845dc8bd716060a1c18d819d07b201943f28685156a3a340378e291cf22ddc75b8ad115962c841f58be900ee1f9434286a115aa39e45bb8eb70e4e054437d8e3f0db22c741b78dbd1d4207c203bc07716e216644618163082633d46298aa308ee) (q (ReplayFast.packedGroup 6 0x4bc57d4015800e2be40148afd007e2c0c018836116b22bfc2e388d917961cc455a8c95002a3c2c020825305463164254803d15f50056003802915f200c41b085c7002a0abc1f28c3c802b001c57c8029002a2bf401f8b0300620d845ac8aff0b8e23643988ab504a60a8c62c84a9007a2bea020c00700522be4581899916b2171c1578349120630f457d83f502d2170c45f8c591666017453189df13ae069a00ac00700522be401c80151ac2115405681a115fa00fc58189990c223be401888c906c22d6471e8aff008e171c46b88d917961cc46cf8ab5061a323c020800715f200a42e382af07ca30f2020c25307ca1d6c61e831f062205ec71489c90aae22740228af9160626640e185b70b3604f41508041057d011665280bb16be02ac23183db007a2c2473c83d11a2e36b4104806a807f001c0148af900620d842e386c707ca30f2018caf9000e00a457e8731156a077c58186c70b8e240c018800715f200a457e8731156a077c58186c70b8e240c00880088063290412a88ad0a7a16d40dd800715f200c406a81048077001c57c86c715f626bc63340399d6e00a60148afc8037001c00d80ca806f03ec0e3402184c216ac25c400d8422223c130400991e22be2003c00d004234a40048af915fa00340108d75192a345c5aa8381000e367c1cf80ab19762bbc3b6873100722bfc2d684b707ca28e4397832105d2200a004c03b0091001e57e80210e6200fc024800703ca2c02003caf915fa00a40108d29008a003457d803f15fe0124028848f1df21e2c6cf8d1705c218fc4188c1d1b5a38f471b80371aea06cc200885f002a3adc746804f037238a45808e7917d211dc545881f01f6314c74a81810afa049c7508ea31632356c6b98067094212b44cc800903da27dc1568acb000d01460558af8809f2be40148b6e808b00fc0228af9006e367c0068d1705c218fc4188c1d1b5a35d40d9840110be00fc71e8e3715fe00840248bed1d1a2ad457e87311332047c39381b900521cbc35e808d1a522bec0b480151d6e35cc05583e504be2c9c07880d504d20212022caf9156a2bfc0108afd0e6201244cc811f042a01140eb85a50e5e28e405583e506420ba4401404995f22bfc694800d15f62bf40b48b03022e129c09c82150fea1af40e281ab035e023402283e51669011651c86850fca16b42e0830a807f00840068afb1a520114694800d15f62bf455a803e808b0b5c581403f95f20c6c6368b0115161fec100403995f22bf43988ab5015600e201dcafb05ae2c0a01cc03f160100de0108d29001a2bec01b8e3d0072133410240399b3e003468b82e10c7e20c460e8dad1c5239e459040379b3e003468b82e10c7e20c460e8dad1cf2043a010caf901560082019caf915f60a0c25383c080432be457e800d15f600cc01d8b010506008425381390ce2013c1348191198e05b40ba80370fca1a1407386f100ea133c48187b1093100ce580803300432be40068d17082200e40248d9f05c218fc4188c1d1b5a2ad457e873100422c0c01f8e3d1c6e2bfc77c8d750366100442f80291d6e0794746802b1c52054c3c58b1d17d21ef40288c530302028c147857d1d2a39e407d403f86362f7c0ef403395fa003457d802900660c6c00981d906d500ce57c803f160239e41e78033007e018c57c8afd001a2bec580881f1b3e345c170863f106230746d683cf1c52104401c80491cf238f458e8d750366100442f83d3094e1cc455a831f064601141348b49198e270c152805503bd018e57e8b010e622ad40ef832f1601015657e87e515fe1cc455a88d714720874345868315ee26dc24d404595f22a2c57f80291d6e2ad40208797050a085c454821304023a3446c88d70f56090c4e48f0b091e044410e403f960200fc57e8731156a118c0ef403f80aa2c0457c800d00720d6c022836115f6018c57e800d15f61cc455a850f109e39e401f803306220a6444d406380c6003457d80131cf200ca031c06318cd015657c8afd0052097a022caf915f6092c14c8c66807f2bf4014831b07c20f0a019cefb15fa00a475b8d9f001a345c170863f106230746d68d750366100420880390092217c7148b21025a2fa457d8ab515fe38f43c58b1d1b7a051462981651472380409383431d2a3a34419803315fe23242fc80710b46048a019c443163600fa010cb0115fa07b457c8ab515fa1cc40e9800d15f60a0c58184a70272015405589a71352224c0198af90072358464a800d1a2e10446ba8ab515fa1cc40e9802900aa02ac73c89a9134e224c5af8ca502aa2c0c1438efb1b3e0b8431f8831183a36b40d984010092217c57d82831d6e008458c8bc3069e316c71483f1164202a45f48135064e0d540718e3f0d7a01a40f4821c806700cc060803b03fe19c4660810b180e1f9434283af02de1bc2019caf9156a2bf439881d30052003401c840f00aa02ac73c80331352269c4498f0b1df62c0c6cf8d1705c218fc4188c1d1b5a35d40d984010822012442f8eb7168201141a087131d1a284c714822e808b2be458180391ac232540068d17082235d45af8ca502aa2bf40148e791df6367c170863f106230746d681b30802012442f8afb1d6e03941ee80451aa2316c0ea8e29080a0fc43958355164205140e484df18a62fa4092405783da2bf202ac03915f2003457d82831606) (ReplayFast.packedGroup 6 0xac15781c31292151c3e8802502f22be4014803900362c046cf81871a52210c6b08b091b5a13fc3508d15020e217c3da824f0d9e38fc7468e791c6e067c08783e1001a1fac2d0831b15a22ee43fd8b5903362a8c62986ab006202bc57c40319c5200c42be8e95000a1a142eb80bf0f02370a018c12502ca3c2c030811d03bd00ae57c802300362c0400687eb0d42168452080311c7e033401580a480632be4580800d004629040188e29005601ca018caf90072001c014800d00361fac35085a11602008c520800502fa18347468d611a2a041c6cf81871a52210c5848dad1cf2043c27f885f0b8e0a6c1518551063600c45658ad10ff614f40ac896f19d60a7477d868104b202fc7298e550bae22f40a6403180e60032012c01b001a28e404f402395f200a418d8011002e0f84187875a803b1fac43284e70c4e008a00dc02915f22a7c5ac40158e761d02006caf9002a103c18d83e701562c040068361077e076a006c00d16062c045458015081e2ad4100400d800e2be40068015081a102c20785c71602319c14d8a9109ce0a8c5ec8206801b00a457c80150806103418d801b0e7a00344748008801b00a457c8039160239e46cf8c950176329427088311ac22c246d684ff18d638a44268b5f034607f4590812d1e1600542078afb1a2a019469487b508860fc40df8d7b1c7e1f94006401b8052001c57c83e701560c6c00a8ce5151e0d84206840f0116002455a804d014e0f2411c8256802b2c0457c80071b3e0f9c079802515f634540328d290f6a00c45dc80151cf22c0c77d80a10886022c00e801b016600ca018ce7903da2be40038d9f004a345457d80650f6a34a4581803108860f9c079808b0166007400d80338052001c57c801d01160a1c18d80ab07b22a3c524807f162a2c3c1b88383023613e200ec389000d006e57c800700723a341f3808b01663bec6cf8ca5192a2d7c27080bb1062009468a810d1b5a06a42008afb0f6a0e7c42f84050a5a04b45f48b03050e03cc019803f18a605940e58163082633d478580b10036001c57c852f05e22fbc261808b16060f9c055849d08ba125c56c8c9918ea051c29d80f480370eac189857d00363a5414f83f1003a38a201fce8d15463a8475183ab12720adc002832b055100ce0038af908e2052c5a0403195f20c6c055832f03dd009600f8b0303da005657c80ab06360f9c5dc872f077d0016580800380522be40038afd0e622ad400a80031606077c1b08b5915fe107c1f282af01dd000e57e8025198e1a84018800715f22bf400a80250d422bec2538cc7000a000c267868500662be43508afb198e130c19c8215012627241528c488067002c2e385f704d204e414187b10332271456489030ca23474674822d047a08fc2de87a10dd6033c06885ad1a1100c657f802915f22bec2538b591592004c1af8c66804f001c57c8afb050604e43898043025100960028003099e00543428afd156a0b04029802718a200cc26484bd09860854126840f13520092013c0050006133c00a82c100a62bf455a8aff01f2132425e824d081e269c4d4802580522be418d83e5033a0f0c00f8afb013e301c06b802915f2001c18d819d07860f441ec8685188603cc1498c0704720a5406980ab00fe020458a8a1d0a32048410f83a511d5007e0148af916b21ea4527400595f200a400a8afd0e622ad40ef836111b2235c5ac89c915fe1ddc019400395f2001c77d85c715f200a400a86851a522bf43988d9f156a007c18d83e10062000c3bb804700922b2c5688b590b6a0d6c0ce87a9004e2bec1278e29030e1e543da81a510860f8c2ab8dad19aa00140148af9000e2d6418d85b50f522bec0ce8cc30a1e2a4401f802506d604c406282310482089c1f68044807f00a457c8d6116b20c6c07c8b291e1601ba002c201134e26a400280790386169c51889e3125225245a58f0b1ac20a84037881906b23322002c02915f2001c5ac831b0b6a1ea457d835b0d0a1cc455a89a7097201e401185fd13c635843b58f0b049201bc0808b29004a1942001c02915f2001c00a801f07c2022c05980ab01e62bf418d803f008200141df85b5028614f46618003008a009406180b70472034c06b8cfa800b2be40038afd008202ac00282350662194457c8029000e2bf40ed840f002a358c1f0831b0d0a005c15a82eb062e03b400186d9104225bc15e86f70d821b0c711404995fa1cc40ed85b90436269c5a8404795f20c6c3fd40318d4200c2022c00715f20a1c18d87b1061e292403f8b150189001657c800715fa076c4d480150e6215043e080f307c20c6c342800508fa1b640c582e517b20a32002c00715f22bf40ed89a9002a1cc42a087c11ac602ac34286f7165e1b04361800500b21c4c5098463031a25bc135404195f202ac1f0831b02820efc2da87a900ed00fe57c831b15f6129c47487b10931007e3428afd15fe28e400f803118a200ce0038af907ca02ac005801f15f60a0c57f868515fa276c18a8053188608e46038b79044e1e842de80d1006500c657c8afb094e331c50185f70f61007e57c800715fe28e43428afd156a2ecc106826102a21a8402982a1062a0f940558c43000a20a437f8c07044e08f42278137003e286c0b04015800e2be401885c706c200fc581801507ca00a457c80070eb630f4243847f0292))) (q (q (ReplayFast.packedGroup 5 0x12006cafd1772003457e87e5156a001434281f7048d003657e80131772003400880171606198c01e81dc802f00a40038af90156016c2e386c7115a240c1fe804b0a7a0354082401195fa00a40038af90026171c01d8b0315f605a43f28bb901560a9c1f2816700b6009414d872f14721a14095818f084a07ca006c02915f2001c0098afd0b8e00340048b031516207c05583e51992240c157841f0431002601480210022005c191800880432bf40098af9000e2bec25381390b8e1f9463389c3081a078c51c88250fea1a1c11e8025084900360148afd002600e40018007003a2be4694834d1d4600342e38e8d0fca008c34f802080472c0c77d80ab1b420f9402d8e791b3e061c1d18b091b5a021c3bb89db04b23294029802501f608e411e80d901261652010c01315fa2a2c01e8218801b004c51c800c803f004c001882d10a21fba006c02b00422bf400988c90fca007c003802915f22bf405588c918f6008c0048beb01262c0c0298a8b035a003200fc01f106600142aa89230bca294c4a8402180422bea015c02915fa000c57c800701560f9402d82250c96031c58140258026001c57c80530b5a310a010c02115fa004c5d287e5168623245688acb0c0220cc0028685041e13bc18a89751506157a010cafd002623243f28ab517722b445658833000a1a1401085fb12361dac18a820112ea09e42af402395f223cc003401f95fa004c1ab800e803b3584005c0030015006e0018e3c80272bfc001c0031601003e10a821c801b2be45808a8b006a0a0c40f80de80072bf439880031606011c0ee400395fa2be4003800315f607642e387b1003d000e0068b0100062a4400e89a711ae081a001cb01001a1fac0018029000e2be4580800f11ae269c00687eb06362ad439886850bae0f2412481f90406204c5ac80c516fe1a3a007caf9000e008c2e3801315f200a4015801b00622d641bf83e115962c04464800d01c22acc01187eb0d42168418d82a3001e02d45ba80050a7a03340be818302b225bc14e84b90d02080436c8a830df21bf4588807d12ee182c45e8345067a133c01940138536004c0148af9000e00e400d8b011b3e061c69488431ac22c246d684ff0d423454083885f005600c45ac838306fe171c1f08bb9044a3bec46480231cf200343f585a106360a6c32887b1055e04c40e18025013e151c1198e3f099e2e9c2e48b93021e0944594802d0db201ec0968e2900a61adc3608be9007e001c07f81c0807f3c2c4618163082633d46298145017e000c04885e1142100ce02984d880632c04039800c80572be400380230b8e00ac0ec89c3189100ae350800d0fd6) (ReplayFast.packedGroup 4 0x55c010871304762a1c20789cd000211e4588401980062bf400980071602007c006828b147220cc4648b030ad61dec4ba817708fa13645b18855170615440ab80210e2608ec543840f0abe000200acaf90212000c581801f003200ac02f837b06ee0dcc1d483a106e200543258af915fa001c0098403050e02cc5ea80ab0a5612ec1678103011e2cc4501805308b61a1c3094015960200a457c801d0006006c01c801f1a520d3400a8e791b3e1e6c77d8f0b005a000c325402d994a097c46e83cf16120e8c7148dad0152043c5f48029000e2be4001803916060a1c77d8bd50156097c1558113079e00dc115402b800e0914041865315f1007e00b8b02802b2c0c00b801d16022bf40098d9f119234a4006802b030e1ed43508435002a038c3988095005e00441f7823b0f9606d40e18535003d00ae580800700162be400e8afd001a34a46cf88c916062bec68b82830272061c55a87310416010c1a0840f07ba0754208843480471a8433a402195fa2acc11040159a2a1042008cafd0e62003461f400f95fa004c3f585ad002a16dc14e801315fa28e4350868101fa2502006cb0115f2001c57e801317721f940068cc70d5a1abc3d986a117b22bec0078afd001a1abc3568bd917720772007cb030bee129c56485c7002e0a6c63d800f0bc2)) (q (ReplayFast.packedGroup 3 0x2ecc3064009802e2c0a003cafd1602002c0068b03156a1cc400481d3198e1abc356840f17b2009a002c01316021dec0068afd001e008a000cafd0fca2c0c00f800d000a001c5808afd00260a2c559883311921cc40bf820b0d0a246c389823b03d62a1c2078975000205dc11b4005802a00141678024802b2c0c00a801f0032000c57e8013000e2c045d787dd001a0a2c51c8833119215ac3bd89750042001c5808af915fa004c3bd8baf0fba00341458a3915661b7c27b802915fa2c040098833165e0cac48f88191146340a014cafb000204e42de834108421e7c2c48550804330e437784b70d0210cc42a8b830aa2) (ReplayFast.packedGroup 2 0x4580800d00ad0006004800700022bf400986a10d0a00443f281cc8003006c0018039003a2c040098afd032a367c0048d29069a001c0c38b091b5a00040028e79010e329451c8efb0746054c5f48e291d1a036407d84771d2a314c0b2816b0afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048000002000008080001000000004000800089000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048000002000008080001000000004000800089000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048000002000008080001000000004000800089000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 84, 87, 91, 107, 122, 156, 175, 183, 205, 231, 234, 243] 0x8048000002000008080001000000004000800089000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
