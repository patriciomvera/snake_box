import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1706d929e)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722d452835)) (.fork (leaf 0xc21742d84d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1538f6)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x20220430841) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10815d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61d439863) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62d459893)) (.fork (leaf 0x102159) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc598a7)) (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c16f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2b9)) (leaf 0x1e22c456831)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1558fa)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15e23c4580f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1736df2a0)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x18ff1862e)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x1962ac45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3544a855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11620c05803)) (.fork (leaf 0x1622b4558a5) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1548f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x120890))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1528f4)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xee1642b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15687c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1922a444809) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6a054)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16a2cc52835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1508f0)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e6f52a6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124898))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2984b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xb215c29847) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c69853)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17a2844e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x151872)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b5)) (leaf 0x1e22c456891)) (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x181efc2a8)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e62dc59833)) (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17aeee2a4)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c234466851)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1887092ac)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xda1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x150870)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42e855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432825) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d452835)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1578fe)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17def42a6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10915d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x173ee02a0)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce31c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b3)) (leaf 0x1822c456831)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102175) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45582d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2444780f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x107163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a6ed2a4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1568fc)) (leaf 0x1622bc54831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5582f) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x172ede2a0)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2d452835)) (.fork (leaf 0xfa1742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18c7112ae)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x154878)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae15c29817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x15e29c4782f)) (.fork (leaf 0xee1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c436851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x19222424809)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x185703604)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6704e)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16a2cc52895)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc53837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x2b7)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15587a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13224444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea1b432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x153876)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438861) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10615d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822c457831)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846f8d1)) (.fork (leaf 0x15623445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1bd)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a411543fb87c20f7c11443f5977227340f489d087cf0f3c1e5822887ab0ea41d7822c87a7412482c42f185e23a9a1d6c2f11d490eae1788ea287330bc4750439785e23a7a133c2671b750e4e1338db8871b099c6db437584ce36d21aec2671b650a3e1478dac86af0a3c6d5434f851e36a21a6c28f1b4d0d2e1478da485370a6c6c74349853636321a3c29b1b150d1614d8d8886870a6c6c34341801635fa19fc2df1a590cf616f8d2a86630b7c694432585be349a190c1471a150b0e1618cfa863b0b0c67c42cb859633b2174c2cb19d50a1666e82e9050a333a18dc2e919950c365d5877281372ea404d4061975a0182024cba900910c265af86ad11110c1e4d78bbb095a11c2182c48508e50c0e1ed82288603160417fc77f104d0bf65db857706760e6a17dc73f0e822f1a17cc93b153a297a17bc93b153a259203fc07f04510bd675c8ebb05e70cf45db42f19d36000474e42ef9336267c5e342ed892611da16ecbb10fe631143f842a19a06341404cc6af01322ee2057c0af17690a6e6c182511b090a3e6d08da30f150a0e6c88bfd1b250a066de8dbf02d305a45d887ac84cf36bc12a8db0829335c46b78bf51a8d03f607e8d5a8017002c6b58d5b04ca002c14c82df1ad6052468e8d2d1a7e002c16f81471ad605246b68d531aaa351c69d8d2b05da346a132cd3117e634ca0a4cd5b1a262f9c68a400b85de052416f8d2f0532348416e8d1105863404140826705060a3c14d82650016415c82a8c908017002c64f426584ca32b214dc29b196d0a3e1478cc485070a0c66a426784ce3392140c2a119e5052616f8299028e0b0c1658d431a8a34cc6968d1d1a3e34546868cfb19da0bc41428281199a333c6648cbd029232ea178ccdd0e3e3362177c2df0532051c6ab8d591a8e0bac69f8d2d1a3e0bb66858d0317c23412175cd471a622fb469942e985d232e41248cba85d30a0465e42df9a46094c6924299828e0b74687414785be0ba414c82850502337c6708cd9199a333c6648cbd028e32ea174c2cb19dd0b7e1618cfc85bb0b7416582a119e10b761618cfe8597339c0018ce8858733d41278cf68543099c14c8ce284cf0a0c1338cd285070a3c1418cc2851f0a6c1478cb485370a6c150905520a6323a150c00b19390a6e1328caa8533099c1428cd084cf0a0c1338cc085070a3c1418cb2851f0a3c14c905320a2323214cc00b19350a3e1328ca8850b099c1408cbe84cf0a0c1338cb085070a0c1429051209e322a142c00b19310a0e1328ca68503099c6578281050641348258c868507002c64a428184ca328a133c2670502413c8268c888503002c64b4267994a09965d68ca080172ea464940098012310c0054263801231040054261801230fc005425f801230f40054259801230dc0054007801230640054005800a2f5c0034255800a2f540034253800a2f4c0034003800a2f44003400180022f3c001425180022f34001424f80022f2c001424980022f240014231975e2eac5e1422d975a2ea45e0422b97562ebc5df422997522eb45de42279742002a110cb87001508665c1800a842f2c7400542159636002a100cb15001507ee51f800a83eb258c00341ef92c2001a0f6c95f000d07ae4ae800683d3256c00341e792b2001a0f2c957000d078e4aa800683c3254c00341d392a2001a0e8c9290005073e4938002839b249400141cb9242000a0e4c91f0005071e48c800a838b245c00541c38f3e001a0dec79b000d06ee3cb800683731e5400341b78f26001a0dac791000d06c63ac8002835f1d5c00141ad8ea6000a0d5c751000506a63a78002834f1b5c00341a18daa001a0cfc6d1000d063e3668006831b1b1c003418b8d8a001a0c4c6970005061e3488002830b1a3400141838d0e001a0bfc685000d05f6341800682eb1a04003415f8cfe001a0a9c67d000d054633d8006829f19e4003414d8cee001a0a5c675000d052631e8002828f18ec0014145800e18e40024141800e18dc002413d800e18d40024131800e18cc002412d800e18c40024129800e18bc0024121800618b40004115800618ac0004113800618a4000410f8006189c000410d80061894000410b8006188c00041098012188400541078c1e0022082c6090011040e302800881eb180c00440ed8bf20022071c5f7001103862ca800881b3164c00440d589860022066c4c10011032625f8008818f0d3400240c586960012061c349000903061a28004817f0d0c00240bd867e001205dc309000102e61838000816f0c1400040b585fe0002059c2fd000102c617c8000814f0bc400440a382a60012050c1510009024e0a7800481170534002408982960012042c1490009020e0a380048103043c000407f821a000203ec10b000101ee083800080f303240024077818a001203ac0c3000901ce060800480e302fc002406f817a0012036c0bb000901ae05b800480d30214000406580fe000202fc077000901760398004808b01c4002404380da0012018c06b000900be0348004805b00c4000402b805e0002014c02d0001009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x3f46b34321864234ec1a081491a9d0cf61a08149067a354c6b4800b1b011c7e1408dc8850737746ed871f1b960a0c6e6471f8586366c1ab839306930a046e342c386921c7c1988d6905860cf46aa471f9afa0cc46b18d5b1af635c45fb8d6e86630b0c6a88d4f05d60b2e1428d3685870a141908d3c850b0cc438f872105860b2c38e82848e430a84684471f8de2346238eccd90ce6335a38cce8d000e3a3a389cec7000a3b22380cbb71daa2eec1b38ed68dff3e3425c8f8e8df73fbc57a8ff08def40645ae90168de740e4131903a867f41040049042867b0c846a0833f0de20a6468e4321867a1bcc15083208de71bc468d426984d22ed2378cd13015e3452025c6631752012a377c08f010d1b5e199836106151b5649e89d48da719643fa46cf8efe20921acc00106b21b3a368cb8b15e22b62367c3150615123e3538888806f123c24280370e191b365768ada8d972ee43558a1f0d291b2636e86530c951b1e4d686a30d311b163c580af04d11b0e33c86c18db61b7411546bf95d62b6a35dc42904551ae6354824f135a1ac42af46b583c6074c34a46af904606d434bc18304611a565dc86931906274a349c9cb177106d640f81b510451a465da85eb0d161a3e5da80890d1b0294116468b976a04cc31d46879eba3d7c2fe8a1d17711a165a08c83168d0c0e1eb830284e309c45da468395b231ac56f468192161ca233fcb73168102fe21780bf086919f65d881670aae065233dc7ef176119e6396818d0cef1cdc1184675840a081c114467196b22d2223acbbb01ca11d2335c8eb05922ec2332cbe30479197613b811f047d19462df827b0475193e09c82688c9b081c043464989ce139411446478a9615545e24645976e12e41d246439332268c11846419772274463d89d2831b1cb40c687288c7f27345dc463d8b6a13442d4463b84ee09ba044c26904da022431cc279045918de3a4874b178d18d654f8a9b15322a7411887430e8a2f1a319cfcf15423f42318c419086218be50c8a1f046118b65dc82310d3e10644e9462b9432285450f82310c4b20f45e3462395d6259c56c462184722f7c11e452f8bca14ba30dc6a30e11185e5548aa5178d154e2a9822a8c27407c2f790208c1b1e1411545db9c3621e44438b428bab209c62588248aa72ec43d287850e16154c39a861d0c19157648585da873f2a8c5538bc6807713b45a040398d5217d45dc40378d522ee201ac967131100960128bb4804f0e7c5db4025804600843098027006e009401d8bb100ba109c5db83a308de0e7c58982f3006a1dfc5488af30ab900d601b8bb115e6009c309805d00420e8c23782f3176e0e7c58980350076008c01c84bf004a00dc5d88427000609242ea82310c2e189401b80250046008401a803b004e000c01c8613176e0174237839f04922ec421384bf07460bcc58985d50462165c30b856b152a18843d587ef105e188c1318b8b173e2d5430d46299bf2383a313ce4504fa391a312c59717621eac3f78add152a20bc4198b8b0c472dac5b8861d178e1c2c4ca86db1316259c11546219066265c58f45d58baa130230fc7a50851187639c873b0b35186e2fa8bb88c3327545dc46178f0a2c2c2d34615830a06b41154613976e12a45dd460f8b7a08f2306ca93151a079411846098eca1d6a303c785151917e64ca85f8860315fc180418b8316063c3974605a006097c802442791ce23ec213860398260aa22fecf5d088a3d7a2fdcfcf1fa22aac55682308bf31cec52245f7968a31d45a445f5977611d461784708be71eac56d45ed9e5e3d122f3cf9904b23e6a2d0d0230b4117765dd83d908e1176e47386df172e1ed428f88dc8bab2eec3548bb9078611c22d5c9b50985163637886f50b1a162a2d3c5910b2e2a42294c52920591686294902a8b3b2a6c54c8bc6897312e45db445b8f4a1e1422d459b96e22dac5e345998b1a1cba2cbc1eb03de261a2cac2ab18220a9a2c9c8e70dbe1c2a2c8c1d303c2261a2c6cc4b0e61161e5d888e70b0d162e37886f50e5d161e3da85728af32e4c5b8890d174d15ce5d887ef03761fb22aec55d176107a60cf81e88ae31ed45cb8adc83d307a4118456d89522eda2afc6db0d3115760e181bd0fd5156e3b582308ab328c4239c473177507a60f481ed130d07a60cf81e88aa72ec4416875d0fe915264178833178d14b67e7852d1fa114be10485a88a5728345e34529a04e09848144525900e200c28c451f90e221bc11544ed936613b228ec6f30df61cba28dcb91174d14663948c570e55143648586df0e51140e0d3823089ff239c36f870889f330c423944f78f6a2b72279c21f054d13be3d58ae089db26c411544c784220aa2262c81f18d22082261c471177513063848c570e0d12fe51884b388ea2eea213c8fb084d12665d887ed18d21faa0f4c1e90461125e0fa823088f30f0c23c4495927e2d6452d441b88362ee2237cbb70746308c1cf43a387462eda236c2610bf9119e2588bb685630b6415844619762239c3da845c88bf24cc4c4445d9762197c57987ec88b7094442f87630eb5116642f8b5f1685115e5da812f04e110a63c2881e884f080c1584425888610fc116441f8f4a105220cca01083110761f183e50451106e1fa89d10833281411844158f0a1d6a209c82918ca208a207c93d08032a7452e43fd934a) (ReplayFast.packedGroup 6 0x214e7848f1e90a30e3477942f19cd60bc2426ce6d05e1212e7208e569093390c72c483f9c2e38aa41ace191c59002e0058e069053002c702481d9abe0d0a142c81d050a34e240ecd351a990cfe818833e872740bc19f4357a06240d21a4d02f2069034e0698dee8637034c6f6400b81a6002c6f842c386363752069c81d06920e4c1ab80d30586367240ec31b1bb1206e18d8dd6867f40cc19f4529a04a14a237bd0150ded206680986f68ebb40443ae4817a01e1d72302cfed0c0920567f586048de33fa437848139fce1bc2344cfe50d111bfe7f18688875b3e2c1d643ab9f120eaa2f3cf870bce1bfc7c945e78bce3e7a408cf4b100f3cdc3fdcf250ff33c3c3a1cef90e270bd4772438d9d6e0e321baceb506e90d3e759834e8e033abc1a642f5872e1c043898ead05ea3af2389c7131d951c063808ed885e339f417843459cf60d12192ce7906491c6673a831c872f1fd41cb87191ce61d0c74147198e323a423face5d0fe739243f8ce330fdf38743f6ce0d0e3b37dc1aecde306970a046e743439aea0ba2140c6fb05020d741a58d951ae60d0a140c2811b811bee6ae86f39a6a3522150ccc905410f4e66382a0867f0f4c19f86f3207d0cfe19f904687a70f4c37d86f320791bee19f90448c0b181480086fb1fed1816302900a8de31bc47ff86fb1fe91bc630290088d131a247fe86fb1fe51a263029006875b0eb437f8f96875b179c7d143ab87561bfc7ca43ab8bce3e821ccc3990dfe3e421ccc5e71f390e361c6839905ea3b121ccc7131da50e363808ee086eb0dd41c682f51d850e363898ed086eb1c0476f434f869e0dd417a8ec086eb1c4c767434f8e023b721a6c34d069e0bd475f434f8e263b321a6c7011db50bc6178834d0e863a2a1a6c7191d310d161d683450e863a221a2c7191d2d0c961d583250e863a1a192c7191d290c761cc831d0e863a1218ec7191d250c6e18d838d01a636641a7431b85023712174c2e906ea0d341a28d9685d30a046e142a1864a1bc4150831d05d20c6c38e462b8ece217c3ad42fb8006210c17d86690d1100e601c84c08c4b280c4ff86250831119e50e862a82df25ac23384c2811302245da411184a205bc09a81108fd70ae4092823c8e7f3d747af86870e7d1f9e0b382248e9b12243a6469f89122ee45ac874c8d33093c34f86988dab2ee450886d48d9f20b4367426384c62e2c5cf4087849e023404346d780021b5a3b8c251099e046c08846d3976220c436946e397622bb43b887f28d8f093c36346c9849e1b6c363466584ee047c332865c8c9b0924364460984a2182231dc24f0156021a31bc24f0c9918d65da812f0c75146e54c8a9b0c6e18d209bc25102da04dc08840098012146a30dc6e30c351f96127855e8af300242bc42e585ae0b9217bc00505ed10561288414883f094420f46ef9ae21cf46b740df81be093c05483c9041e1bba3f1c70b189e1c420cbc2a918120ab20cacbb1032a2fe40cb40cb84a6032a003c007123910262048bb88fb30004495426184c22e223e9c00512c9182e131860a88f711ec5dd447788ee2eea36cc2530db11f2e4e98bb88f93273c5dc413f8f162eb409f430b80020c2a3d6c9d117711e8e00186888f430964522479f84a20442205c40b177110362068bb8882310445dc479d849e021a019c2490065055612a81548337066c5d8479b832a2ec20c8c19117611e660cb8bb0833306645d8475b84a21d6a135c26b176909b61368bb484df09bc5da439d873a2eda3cbc7f117611e563f58bb08f271fcc5d847918fda2ec23c7c263173d0e961d28bb68eb30e6c5db461180122e9a1a3c24f0d310cc6004861085972ec43d58af30fe109965d8883315f21fc2069c34701a635e46b7873d1ae1034e3ac83311ab609941988d5b0eb2034c1658d4d1a6a0c9437882a1063a0ba438e831b198e2f6466442659a8e352c13282ca81a734c40698d328f1b080c16982b28327064c5d8436986c20da41144493892612ca2c9c65f0b25026e04c809a8f1337cc41a8df48f0f135411447838012184217fc82d05fd1e0620981b5106208c23beca1314362f1a3bccb0b0ee72b7463f8ad68e3b1c7466d43318662358a37bc6f720391d7637b901a8eb30cc46b242a18542341a378c6f11a2d1d5e5818adc8eab2ee449f8a2b13991d4e073820f079d1d4611d8bff047d1d3e2c1856f17891d365dc84930e9724fc4ea47499ff22c347fd40a38246028c11e43b19e160ec478643cf849e0f3c37747479eba281c7af4745908607e4118800504591d0e74082d71cfd1d0672a8e391c611cfe50a8bc68e4f2eec2388beb08f516062c08bb68e4b10742d44723878611da390c477184e11c238fca0313fe2f1a253cbb504ea09ba23fcbbb08fe129c23d471582ce0ae415746ed8afe05742a2464b92d2195c4c443a18f621edc11542d785ae2ed2112c2bf0551088e112822304510d060b382a8867b2c2c2144321824e1882175cbb1024e0b140c942df82a605fc4c3429b8ce60a661d08bb6851f1f143e3822a8507092432542678f821eec1154127824e1dc45d84147888210f45e240fd9e160f04786400b85061c7c133828f0586367c14d833d0642002c0a3829905be35fc6b78d811a620bac07e8d331ae21bb468240fd9a16347c07e8d331ae21c5468a40fd9a5a346c6958d411aa6))) (q (ReplayFast.packedGroup 6 0xd2c3148788880f250420380990c7d025e2e3809694d73bdc5db8f191e3629661d88eff14af3b8c77544799776122423c4a559e2a3c5c1d88ee30fe9291629488170b422912529caf312a5119e10a846694a3123427cc4f90965293e25483c3085d290e5758ade90532d6449b8a5a80170f4c4148a4f1bbe292c521800a949f0c6c0054a4b83be372a1e9cd91024e364a150c2a10cc60f4a524cf8314623e02522d037067d290e16180d2924324845dc4059819e059402c4a4182ce28fe2bb8544947b1e246e6403d976200f42a881250325014e50f8692804b014c0128032819303340648434925b24b451dc9470fb1274e4e98a929473122423e4a37926a296a510c33b095210e2165c7ab0595016602c803d00651cae0a7817d0e55255e4ab8bba943b08c445b893b03de264250dc7370cb6248c508cc4d0e15283e39c873b178d28365dc89410d5a18fa503cc4f0c3127fe0f681e70f9127f64c789910cc62bd40c949f591ea197c26049ef95e613ba4f5c17313d30b642ca49df97622bfc3b7849893bb2bbc13149db862e27524ecc98b03ce26223afc22b04ce1ddc3af49d5866a0c2a18cc31915d6296a4e9c1e5151927465dd8363139f12a439349cd96b22ee24a8cf431eaa25424b1c9631321272e1db822c9393178c2d449c7848a08ea4acc2d112b1270e416823091df20bc411452d9fb23f6c2968fbf1f85222649787d8812f025c4d045c19f863f521b8c5c10c150ba64778888850b3cf47a88f6482930a140a482e886df0dbc1b8819293833bac77f48479be6211c6fa430991ea0c220efcdf303be37d24decf5d08aa3d7a4ddc7a1178d26e63bf8a930386209a4dbcfb31f8526d64a48230935f0d241c949a385e610e24d0c125046d26762db85a88c5f3d743178f5e93372bcc56c419f8c32067c31f4997927e2bac0de499592661f624c2c36506be08a210dc21b043a08a24bfc20d041e08a24becdf3107637d24b5cea912863aaa4b2c93f14c92546432889110ce3de443483ab12a1258e624898e92c31d6c115475f84561d7c3ad495f9eaa3da24aec13102520544357495b85b225660b982a682b7016c0ad4337866e0c2a279c2d309e5255e244847282bf1e440af879292ab0554116495387422b62165c2cb18ba19ea4a8c86d1f5625347db894f9f8e3f624a6c887102614a440b83490b420e4a16dc2db1789088e1b2835f044525165dd8477185211ca3d2c7a50f5208aa498ce231c7124ae5dd80dd091211da0deca5b037a298a494c2a7180e0ab2493c73318a61cb2492caeb127e05d64c481751321248e32d87370e1d248620c823112721f2a48fcaeb11d5247639a86b70e5d246e2a886ec92332ee449f8b690c7d245e32f8aff1311244e35e8346922315ac2a2490f9452197c484c6ad11ea1c22483c7ab0f8608945d848d991ce2362481c78b151923fe0bf81750e1523f639a86a70e1923ae45688b6806f123439a80368f2b2984456815302fa1e52472c26b180209b246dc8e111b31e9c46e421984322f1a3d9c8710f66195c28f48d382f205ec18148d18caa0a0a462cbb504ee04bc45448c18f7a1ee411548bf82c608a23eec0af015a1ca23eac2d105651ece3d987af0455069e3ea87dd14b506860d081a7000d195e32b8282912b133c26682288ceb08a433a88bc81af0f6c06b8894917b04640ab879e91772ed413c80a504d522e635487350e1922de5318a6112761db411848b594c207ac52d48b38bca17bc5a048b18576037410182b2915f08a433a8110915b2a7454f82308d331ac434c48ab96b62d0a454cbb504de2fa413848a78b722d745a140db8f6a2bb4570403f86b6036c01f478789a61e1a452c5e51769056e01e80db02b600ca451c3390615228618b830a913f04d43cf489d89c61384114489b83ae076c116489989b2225e2da85a8912b02ac046863682ef2d645a1403f807e05dc01948938dce0d1a24dc49b14562ee21b6c36b06da08a2448cf691ed617f47a88f331e791a267e98688911f3ec47e2488d9f623f021cccfa71f0a0e62445cf611ee520761cb8f5290233ce47a948079e723d323fdcf111e4d1fe617a8efa8feb3b9c77d47019dce3c0218ec31d0e011c6638c87008fe7392c72f47f19c9639923f7c5ff1c691fb670f8e348e8b387c71d435d86ba383a140c2811bd51d0e6e88dea8e3b0a046f247139ba2379237dc6f710223d8a37bc397100e3d3a1cbc3970ff63cea1cbc34d0ff23ca21a6c34d0e863c4a1a6c2f50e263bf217ac2f5063a0d341cb8eb085eb0bd4774431d8dee0c743fa8e768def1bcc3f98e608de718043f88e4c8c0317fc3f78e368bff17fc3f68e208bff0d7438e8e1086bb0d2c1ae8dfa86970a041a58de685030d0c1408dd28bf3289412c85f88be312e451b458f907607c43a2455f93661a8412788610d7a157a25ecb9b1471128e25e84a289d7163c27540678b1e019a028c58f00a10c9e2f88326828717c40a1409d8be202720ffc60103fd172e2ff85ca850b0a1440e42e9850a357c17486fb1aed0d0e14283430de63582302c6050ded205640a86f69033181440c4887902a2062442cfcd1fbd22067e58fde90ff3f347ee486d9f963f72435cfad1f7921a67d68fba90cf3df41d648659eb63dba431cf591edd216e7ad8f6c90b33d647b648579e5e3d1a42acf071e39) (q (ReplayFast.packedGroup 6 0x2f8c11f4b63812a08b24f5c0e513d513be58584ee96270aa45f782ae92a72bb44a9426196c60982424c8491c7a38c2113cb5b14b5063e385818f0e1108661138218961b003c0098303066612a42174137823a04da435cbbb07ae2aca434c17f02a21cc2433c86710d50eb61d6886a869f0eb44344325864a0d3a18dc31b1c012a3e0698e0290d72c34435438d961a3ee21bac37512d60e3477a48fb86ea3bc2420c3751ddd0eae7bd83aa907b039c5fb473f8bfa2ee43178841107a1cfa164c2c911f62ec21cdcbb715262a3c58982f307352fd60968bf497ff00445ff49ef961627ba60bc2bb12fe0ab25cfc36904521e1c5cf44678386119a571c6df15c5302615d80dd02e61f52587c4a91775276e1af83cb13b52b165148c1680132c3c00446d3825a1b4a059c0b301620fb421c499592ce265218cc3170631241e3df8906955b2d645a145c996ba1722503c361181127fe4b48ac48c9b19b432643c589a60f1418b86d68c772ab45dc421d843a039c1ed863a83cf079c5dc81ed140e27fa5d4c4cd07ae0ce41ac432392862ea4191474390361d0a61ec3c3144130de49b89d69867167428d88f10e1930be5b98b48985b24fc5758988984f2ec432f8af3093130965ac88b4984312e45dd847b06c62eda60fc4dd1837137c1144c1990ba2d0a602c56b0af6301260bc6ad182b24fc5b489d69823269c5b98aa8981313744ea4c079ef20eaa602c2bd056a2f12601c14b0e1d2ffe44e89d497fb2d645a44bfb9776225c074894497ef03a411440fb81ba03ea5fac8ad0eda2972595cbb10ca62caa5f9c7670eb52b163368ac497e319b446846dd8cda1b725f6c9d304612fae4d2894b0fb11f9635187e497cf087c4e44be589ae13641144897912e226426b8228836b08ac16b82d305a219b413381b50d852f8615c823a97bf24fc48b4bdb90ce21a25ecc3bb077e2f125ebc34b06ba18a40ef8dde80d701ac036823a962b3d942f3cb151eea179a472c8e5176901de03a8079047501c6038807704752f563868c450e1d270e41889c297a7070c1184bd196ca1e3a1dfcf0b077e3c323ecc9370fb10eee7868f0b07762eda1dfc3bf176d222e445839892df25bc7864bcf92f63b8a5e6cbb103362f6c0cc4bcb8f762c2c56e4bc982c205941144bc39616099c56b436786ce2eda5e0cbb10cbe23ec3c84bbf818a08b2039c23700e608f25dece391c9d29b65d8865f14d92ece073836c80132454004463984ee18e25d7c3cd175b16e42d44bab8ed6296a5d3c0dd152d2e961e385e50c792e8e4568a929743080c3284299976e0a646108026973f0ccc1e288a0973b2dcc33847a9976a0b4c13d85d9015a09b2326c7a90c99193e5da85eb0c9d114e229846c815302a43ce4b9b961a3eda5ccc0af171d240e481879e972b1aa41184b938f161e7a2c0c5810aee2dcc54a4b8f886a308421949a39296268a5c4ca9518ca2a3a5c3cb5917052e16473811917612e0e52e8c5f14c52e0650f88ad16ff000c227822c96fb252c3ec41f796b62d2a0f9c1f303ee051a5bdcaeb143928de51b822a96eb2dcc5a5466b976219ac08c804488231034208808f062608a21e8cbbb09120f444a24175932205d45ba4b77927e2bac4c8892516eb07b411848ef920a23ba5b7c54712212d9e5148a3117720f0c23d4a39878603742548a3896a337cc6fa81f103f208b2597c4b7015a10ba33bc7350ced022e0c9808b0f352cb611b809304752cae5d8876f15da1e4246dc90b11b52c7e16b82d30e5d2c76370870c96372ec40928041808205940c94b1984aa08c2524ca25145e2f1a506cbb916be28324a8cbb9140e1f223a4c74914923e944a8494d8e92253240ac7491029219e524886687333e9452483988d131d2434446ff8e921bfa2f3ca490bcd206e1e9881a8e3325ac38c42f587a625ac15082f51e010d3e4b5834e8de70f4c15086f31cc90dd64b5837490a325ac428431b87a60c6a161c3d305850a0615083d30501034e1e980d2872f0a844b583d3072e3d3218ec2a112d60f4c18e47f985420f4c4b587f88fdf0f4c15087ee8c030f4c15086008def0a844b583d30ded0d3615083d312d60d34793471d85420f4c38e4b1785420f4c3798e5e86bb0f4c150835c86970f4c150834a86870f4c150834282930f4c15081488bff0f4c15085ff1c7520fe005883e906b002c41a481d87a625ac150881c910f1d2444346058e92181240cc74910311bc63a486f090271d24409486b9f4a21aa434cfa510d10eae52483aa875b29247bf83ac962b3e947d44b0d9f4a3eaa578ca2f0f1d2ba609c879e95cb08a41818339085d2b8e4718aae808b064c022819882e305b40b882288dbb1b743e0828295932ee41158aab126618fa562c6dd0f82234255dc17902f608a255bc6271ca52ad65718ae9178d1b4e09886690cf111465d886d30cb220c422845438a863f82559c4a909852ac65d882bf02ce064a557c90b0f7e2372556c7c918ee1eb2555c9ab135a08aa554cb5916892a9e22480c30459114662f867a889311242288bc4954b2c2c56e4aa3972e065a391cbbb09121c8a54bc2bb032d2a2e0b082248e431c845dd4a879ae21cf46b74a839a621b846994a8197723cd42fe828494ff22b45304a7d82e629ee16882ae94ef24f41184a6d91ea1e42067c2d3019e0ab24a0c2a107a6) (ReplayFast.packedGroup 6 0x385441a47419c7e1d02624c643176e15dc1b1833b09520e925fdcb97168d0b7e3868c470e210a365a3878f0b3505fe16f817f18fe263a144c28d051208b255bc11b113d28ee70482131c1526665da8e311c7a2ada43ccf0b13323c320d7c78b1151062631c8750830f061c5dc8b0b13a606bc0c489ff1555212e2f483308313061c68081eb12a1061e5dd83c3030e212c2428a3103d606246848b0b13a606bc0f28aeb1321212e5dd8cff08ed200e2f28cf488031ff440189d2830f2eec6848bb503d603a40738879030e33fc4258bb717f60d8c5b38d15147610046878b9f04a22f0a5fdcb3903121de458581b103ca290a200c2130802217c5e14a3b83d6342468a8d01176a084c4c78991189219542008c9d128e0bda425c18903d62c2c4ff89d3035e079451d41899a1234040c4818512563cd44258f4912920bda425c141026222b4425492b83d6340451489d690f3319c5db484b976a2eec68081eb031206143e4886110e2396c31382131c12386c41f8e3110960bc41e18f231ee234247868f5f176e3bdc254887903d6061a43cd00d1692319c4958ee31a8e21441a18855103617b406988591c2a389c71e8e531cce0d144208f031e323cb47a08cf31a1a3f845858cc11e7a3cac78a8eff1dd62bac1928a651cc621e470981df1a32197c1b38bfb130d34365dd83c30952319c1b18bfb15a2343268dcb9b1f8d28ee51d822a90f321e46834d1995e617ca68bc7bf0ef1100600284009a2b2bd44c3865f1762154445fca9d14c510065d884011a2905ae0b588be9a2b2ec40b382b9008a340e3328d108cc31fcc38c40478cc2011c5d84cc19a023d7c8108f571ed2301c1d68cc10bce3d947a88f491292340a689c8071115344631c822d012a08fa687ca9d170510060938125080134364c8898f1972198c6248bb1024a059c15c81929a1710dc5f484389a1307840f78b889a0f386c3138e231779341616980e51251340e54e8b889a03078c0fa8b8899ff12a45db4cfd823a044267dcbb70afe0d8c3ac4bfb946211ea1a5ca831ab62a1c1a542718c7209c25e1cad103ca06245a4434395060d0a597ce251c721e4a0f5c1d303d62e22407c8411e05082e5dc8a290d5a1a4a0f2c96712d208aa0c3c1410262061c4568b88830f2ed400282f31292078c0f28947176e2f0c1058b3f167a061c67d8950830f2ed410585e50ef22c2c67987ab04ce203c4e985b71762093c0c281871016049415c87c9046e0f1c5978519097210e41f88bfa99f716e45d28b8314ba298c5d8812715ea059c15c823d008a18e267cc22919ef02ac2174cf589a20f644ce4cf395d6298a5e1c1410262247c5da894703c6084c64e8b3f167a21844b48bc3174a2542678c3ef08710d0e54383428fab05cc3ea4cef96162b6a676c7c50eb531f65488c7d15251cae334833d082608ac35e872a99d7049c0928a5a99d3120c2594ce7857208441a04c4f8902313a58cc44f14322c62672c3251c9e398a671c8430f4533861088b1299bf01f41344ccd999a2d0266eca810bcd336e1698cd984060aba66bcbb90d5a334266ac44513ad334e09c8770864b2a3c1924719951e1c621a2ca8f06892136547884c85e32a3c17847f9951e1fe21a6ca8f069933465dc8b5f0c7d333e0cf8230999b31c45a44ccb969a283a58ccb1904593326195830a998f1e1c2a78544810b02140418198998b03ac2394cc397162e445074cc19f7e0e347e38885129a32fe3198fd8997b0b4415345b18b62182a407c809101e2a4a032c06500d210ba037c43900de10ba1b6c30304520db44514cbb85721f5265ccaf50aa2276432f8bb0996f28a432f8708996b049415c897f011e08da659c6df11c62372658c7471e9132be2db85e107b208442d44cad8b8e08da5e9cb5d16b608da372c66d0dc9213e6f9884f1be91e4e3138e4e82bf057c5e987928b6716cc3054cab8c663f52654cf0b1e1a03f44e54ca796b22dd2490c13102822482190cca106412e565ca8bb891b7217446d4ca5847a08e41648c5181321c225cacb95083528065dc8a0118a126d65d188ad0efe26d454a4ca3915a252454a4ca184f609d45e24c9f8f861eac58982b917612a962bb8aa4993b217c430822a99370b5c1564c999e16190c7864c97961614cc56e4c9598aa2d02649c8a904ee1a3a648cc3f188a22e2547ce71059239ba069ca8f01a630346f440d381a63802606cdf31bea30346ef4c8f9e46315479046e58dca2342646c76f127e296a645c2b901ca059c3c64c89976e0cbc21c80c50745321e5ae859f168d303e10284df15d108d66078234865b0cb41854c7b961631de5758ae098e7297463c8a6098df1b9c374822a98d707740ec8bc498d3147c5a54071845a18e404a806b80e201dc03580ca98cf2eec1e184a91885077e6e68743176237f46ff81df1bbe1c4a544ca891f7d180e06e82bf0557180c1554c65977612c44c285f498872eec1a98c4298c70ae44bf82a898bf152c48841f19762047c0f8819898bb099c40f47d584061f5262dc6df11b931662f38a0b9eca3d9c3a38f49100d14ae505852a98ab0f745dd4c51927a2542337c66f004d313e2458bc4989b0aec06e82a89887121423d4917926a245a620caab0fb130fe35487350e1d29de5ac88ad14fe2e1c3b58a7697ef137426f883c97df3f543784be3847a)))) (q (q (ReplayFast.packedGroup 6 0x20ec0118b59042614e4299853b0a7a2c2c38a82b905ae2acc69482d701ca2d6437085390a762c2c5b98187128219dc0f286a3176a1af43998b1f0cd2308420c8a31127e275a694c6d7095208a408c879f0f16207c41386730cd2317c5da4cab825a04f43b68a7e991f31541ec867098f7090c11e4c778e2a046416b85c298eb24f445f4c5f8f3e1e2c3708c0f0ff204ac64482f315222a74456867704a61aa411682df0fb6011262ec57f176d314e49e867680a71aa40294c0f8bde17943384ac98f7e31d463d887110de0792559c12d027a0c040dd8a7e907715dc5db4829958220a413342e79076210c11842e58232303a144c66d0455050e72282891c8d04fe172813f02860b9a51dc6770da619a4452cc530e6510761f183e5083a0464457477183ca31da0bec1190f3d05360a6817d1045008e0118bba8e2f094c118421595a22d0a011c02304062ed2011c215004614f415c82a88c630c0c261445998aa2aca10acbb7042a315429c86d7107a09444ff8aaa842b08541018bb4842b2edc5da84590236008c10a871488b303a429c883d08370c0c36b421588b22b4c5c58ad1114a106c29c853d0a7614cc51f86ed0ee212a43568b5f01d203743708b0b05ae0a4410a8303078609443cf8bf10f16096c12e881f0cd21c5c5a289b9151a327417981c90c61085614882d7095228fc37680dd0dc21b5c5eb883d0f3e1e2c12d825d104e10bc1798a8d1522085430e46318c62254238bc6ad16be2cc45148ac917861c5c3644459914a106c3568b5f168611644308a3b078628a46554a3b804614f462e82af0582106c5af88a5169217bc5a185390a76317c2bd896b09521ab451489ff1506323c51d4cab93fe2b22647c1471346265262ec41b16be22945a48b4310c2116429c853d0a7614cc51f86ed0ee21ab40748b0b05ae317418183c30f3e1e2c64786ad16be1f044814c8f903e19b44814c5d85ae17bc254853d0a7614e429986ed01d22c2c36b87f9107a0bcc3cf878b18ba26541334c5d903e19b44ca822a920728a456447f98ff210bc12d879e8ee32d7c29c853d16162dcc5a2877113fe32723b8c0011296240c41e441b8836080c5da441b80461c5416b81250836170c5db441b8a7214f40118715024a03a420d83030f3e0f0c5ac82b9176a090c3a88a29013224fc31f45c3935626b462a85390a6614ec29e8b0b0dda1b5c41e82510f3e2aac3c58c5c889720ec0cc441b976e14f429c80230a662d64452853b161612a42e18ad308f628c45da86ed0e2a0b5c09286d7107a1e7c3c5881f0cd2039c0748771057225ac12e824308961fac3a88b730b8e02644dc841a8b871c5429c8b590a7614f45a48d39176a17bc4b5844b820e0ae40928c5f0dae20f43cf824304b61fac3a88b8f0b8e16f42e1809908962f123b8c5230ee20db261dc66908512f5e5148bc397aa1c3c3318192914b2eec10883d90a722292547cb3712822aaa541c85f10c22b224a0c2510f0a250441e48a5933a229251dcc9d13fd26be4d3894b132925ae15b82cd055d205e7e388168897112c31d4941951a0bcc185484591160a843e9c5fd1e650e7e1cf87d2902f3ed4051852d0df71bc440c8817021314a42d089ae81930fec36b40a39f7e3f0c655409d902e1682011c6df0045013e6948bba8047008c471885d172e2aba011cb970df6008c4738aae804725045cb8d3b135626b414786fb057204944b585330a7a064c0228a291906315429c853b1616028c2e185b70b8e28ec55788ed11be008c5dd838b08f612a45db4023976a14f42998b97057201140c98199134e315429d8685176e17bc5dd89d10952130c23d8b7116d6008c025804d009e01440ff809d09421274084825901922f1c05280ab108a026c32e81fc8147198c514850f014601cc11b893f15d630ec116809901e2299457080050e1e07943b08676947715fc5db496b8a6614f4070819911ce2aba4a0c20317691fe6185806504511bee69d89ab0a3e320c4378b35167e2f0c32a86dc87a728ec5418d471ab62a1c3fc439994762a0c5eb42a1991e2a0c51d8a8f073225ac15083d30df63dca3a4ca3b15062502309c6130e912536309894c8ff7323c3fd42f594762a0c54782f48de72a0c51d86f290af323c42b45ed991e17b2140ca8305010e5e6478a8314762a3c1cb431d94762a0c18e4d4b950628ec3fc47ef950628ec3f74601950628ec30046f7991e28ec5418a8f0ded1c76541871c962f2a0c51d8b1686bb2a0c51d835c82932a0c0a44629947618a22ffca3b150617fa41fca3b107d002e51d800b1c2e38b240ecc8f14762a0c547881c8a53184c29445a18c2616826a4cc8f1e55351651d8e149a8728ec7094d41991e3cb269dcbbb1a7621bc43881e51a7f2e5c5858aeb15c21efa69dcb970a7234ec69ecb5d0b6e2d0a69dcaad07b214bc5da47e9808e1fa40c94d3996e619c269bc28f15c1246651489189a6b1c2437584c29a67242c62ec66d18b934c625880e5098534be3bf8a9f18f934b608d879e9a5704ac3cf4d29895a17721a6ca3b191e2a0c77b834c948b184c40c8a449a4f06b452d4d2581ba2eea691caed0f6a2b62690c767044d1fc63f883249a3f1e2c40f4d1d95ea2b6268ac11d1959343644e85a899ff2bac56c44b5896a0cc267ac125195933062f58bb48c27184c5da48359476) (q (ReplayFast.packedGroup 6 0x2c2c3c08bb50262106c5604a8f830e1e0248cc57f176d106e48c80990ea2090c496841a92332c2c0118bb1051a239c109853d05920abc64888ef0f560b5c3c088f917aa1cec5ac853d0a7214ec2998a3f0f56084c585818707ea2dac5b88b9f0a92047448c441b883620f2496c11d0f3d24665c9882691df15fc5db455385a60394153428d80462ec43d585390a6614ec29e8b0b176e15fc51f8ad50aa631544d689ab19061b5c5dd89d108b23244559883d04a22ed411586530c9a19b43f18ad1157e1b3c477873b0cee098c53b867b100620cc146861d030d154e56a8bbb0a7a14e429d8533176e28fc0118bb10f562c2c5478c4d19222acc5648ad117162af4326865f123232dc33d82310d4620cc4968552963f147c5574ad584062ed2564c023176214f45478c4d15661eac6488bb50cbe2bcc4ff845d13de32dc33d87e314ee259c41788330e76200c5ac861505192ace32c87370fc52a3e0118bb1172e2abc438886f136b07944f74889928e22224adc6a3074125066268bba92332ec432f8af30ae51e0617f82310cd21e0245dcb7308a226d237dcfdb0df5013e072804e905303944ad4641859e0ad415746118cee1f8a291c93f0d2513ce07284f28047008c5dd436d9bbe0db2225c1530e19008e011853d176a112c15c82aa88d71fb43f9444b88962e5c011853b08d605dc22c8bb688d734fc438886f03c9112e5db83d90a76008c25484c2883b28c4239437b86f606521b6c71d105104fe20c86a90c81026e51884b280eb1ab448c4069945224fc4c4402380461b8404d80750572107407480e501ba2d6423580690a7214cc29d853d1616148c5cb8ad3157a31d41ec8c11176a0c0c101811902fa1c541b6878b05ae041c40f88270ce619a4225813f176d148e62a83d902ed107604d807501d22ed429c82b90b8631545cb8177083a2ed2290c90b0e290cae35186bd1125027e074897e80eb14e4074807512fe1b5c5db4075976a008c5ac809f157a31d42908715013601d429182b901d2039c06e86e10a7214cc29e832b176d027e290871505ae026c5ac80751696027c5db452395a61f043dd8aab169501d629082b901d2039c06e802316b21b8429c85330a7a2ed4101871500ea2b4c55e8c7506562eda03ac521176a080c38a82d70136148c5db8b73176a14e429082030bde2ebc59b853d0e2a0ae407480e701ba008c5ac86e10a6614ec03a8aeb127e265c24a8d0f0cbe19dc3f087e28a472ab404f8bb686570b5c5ac86d7156608a433b811902fa2f5c12180990d5a08fa119cbb504060ae40be88bb04d620f413b823306160114195822c86db148c0be836c80eb1b5c2548229145224fc08c817d0256335c02280748b87080c53e452181362e5c5ac85210a7214ec58585c3176a17bc370809b0f7e2e5c55788e7107614e4299853b0a7a2c2c4a08bb505460a7c07480e712162edc36b84a90c2208a43c5812b0cd6207c564868e8b872fec5a589ff151d027e07480e70a721b5c04f85c2959319cc64441098c0a1d740844ac195da29da52acf5d089e3d7a4a0c57f176d148629c853b0a7a148c290830b0c230a8c308483b934e329a414c629147a0e62395cef7176e3bb477f8a548c2305f441e4581946a18420f1c91d046107167ec8fc317de29120d8cf5d1ebe26f45bf862e81372edc1098ac90e2a041c16b82b9036211ac62a8c5d01ca03a406e883b16b21b8429c85330a7614f4585882903c6026c62e81b115920394370883b01ba03a41098715057220a45f882d716b22c2c5b98d2f17d6061c33b8c8f17222e2c39589b508321aa416f891d0d6e1b6451989f7038a16020f1c3c3060604643cf878b103e209c3398669089604fc49e8a9d12a2078c548413f8cee08c412986a905be1f6c0228199010a08b4053832f027e0e8c12d825d018a10c2225c2ff089516062ce85808e5719a4452872a905331540118b59042614e429e882907860c0c08c8bb50f3e090c11f8099145221d649f863e8ff331ec3cf41b1976e2b2407480e7042614e40d88c770dae08a20d8c1b104262b2438a82d70572317407480e701ba20ec29c85330a7614f4585887504262b2438a809b01ca03a407380dd10762d6437085390a762c2c5b98d2f17d6061c4a087f9176921d636b84a9045204643cf878b103e209c3398669176a084c3cf878b04b6097421782f315222a3454f8b3118bd20a643086ad16b22b044148c75195621cc33b82de8ff319dc15c85390a6614f458587f90d462f5c08c86d704511fe616b822b036a19b445241b1976e06c462e87c11556008c5ac883b158231d43d58ad304262b2438a81070572026c07480e701ca037437085390a6614ec29e87f905ae0ae45858b731a5e2fac33b82670d461af4399880b151a2f5c19b809e8ff31b5c254822902321e7c0cc8045010a029c09f8c0f0ff201d41798c41193901d660787f904b6090c1978435047e01d4116409f823208a204dcc5d1592008c29c85330a7614f45858ad5157e2c7c2358bb716b231d407480e701ba084c370871505720b5c5598677176a0f0c18181190f3e1e2c0958243103e209c33986690462094c35482df10ea1f6c11f8193008a026c116809f065e01441d183a900952c7e5648bb701d2039c1098539163e1b5c63b8228963f2afc5688ad518ba2b2407480e701ba) (ReplayFast.packedGroup 6 0xc341ca836715d62b6a1cacbb102c205945dd8303176e12a423d84c3107a2a3c1998d0b07e628a42ed8bb1024a080c15c80990d5a13d411b430d97762edc2548aeb15b60d9c261846a84d73bb477f4233943e2c620c3c5e5177612a407380ab0bba0e54217410784ce1aea070cd1f04d503665d882b9176a2eec66d8203055e0b5c07082ab0dc203a40c3812501b20f0c2f8830281b32ec415c8bb504062eec15782cd176e0aac0738cdb05ae03843708187024a08cc2348353130a0c34514810717622bac49f89890cc6064c06c85610a0a13c40a3879f00ea31ea119cbb105722ed410182af176e0aac66d82d701c21b840c38bb1057204945dd84a908f6184c514820316b22bac49f89890cc6064c2788a8f107a1e7c12e82328be328a403a85db013208dc11f84f504861e7a25ecf151a923cf2201c245048e10ba0fdc0450459061e5db820317620ae45dd8b0b14862d645c88a2915d612544cb893f15b631d453187bb03f6319c0c3892504621aa44eb8c3507860c365dd84a908f60e5468541fb824e24fc514807511b60c3445687750cb61b4c25e899303f617c20c3c12718ce100c2028925046e08c444188b881c32eec5db84a901c22ec415c8bb519b6356c10182af1cb62c2c155846b14522ec40928bbb01d21b841b3820305722d6443a8b5912d2259c51482d7181e17bc1238acf13722aa464e81870fd61d4433b850501322f0a43ac23307860c0c2ed82510e5520d6586883c8e571a8c0f242339762049410182b9177611ec39580750eaa026411b823f09ea1414122824304651cae2e383f3080a10d412282408c272ec42b1838b032511ae77b900d1b9a0b0c06988351a8a351c1a181df1a8638a442482f117622a1c1b68e250e82399c1a283750c4e3dc47df8f491fc23ebc235863316b22ae463a8495132e19dc7188b2f1cc60c9447d8f0310a629ac6a088570c26352439587190fe61fb470d8a290d5a220c58e43b79e160edc78645db96b221d2235cef7201a3efc7f08faf0c6638c45978e63064a23ec781885314d6350442b8a451a921cac63f84950e32176c23540e1976a03845dd8bb50bca0f645d882b90556039c10180e913d22d643708b0b17622eec1b383d905720abc16b8bb7095211ec63f8967127e1254679899718ea33ac33b8ac90d461aa40f28267187622b2598c93f19e503865dd85e507b22ec415c82ab01ce080c07489e916b21b845db84a916622ec415c8a3116fe2ec415c80e096ff2494575893f092a33cc4cb88ad18ea33ac33b86a915912cc623d8353072a10e4514893f19e6249445686a9143e275a070caeb01c12b2616f875511062b22070c93f07120e2c6758192814f041c07080a7189d2c6e6f98df516a2094c1734ad597620ae458d404180822ec2522cf491e862912564c5b9080a08da346c439086a0cbc3464ac196b22d2a55fce63064929167aa886511222f6c603886d17363f1c7ec8813148901863398060951f0ccc18545b3858e16ca4f4cbe51339253e4dc8bec929b21b45cd894f1299246607289e891df0ae467044f989f22eea46dc93f16b2067a3cbc82d0ed61e5a45dcb9701b51f4e79f8f5114161f4c7b246d7927e2bac36b487996d2247a064c0c90451205e1ec848d01ba11f23fdc93f15d62da452d476d9a960d343fd86fb87623b8a0fec2e703f91b5e3b68a648c031fd43fd45fb92662df229dc93d14c90f4e2528ce8851b2d7c60c403981ba2eea011c0230aee2eda011c0230afe2eda011c28d004614ec29e8bb10c021b8436f8ad51776396c62682a717762edc25485dd201a17d4799809b17762edc22c8ef71b960b0c06988351a8a377c6f48bb10f1237f46a18e2910920bc46a383430e2618a471287411cce0d141ba82d716161eac5438bb51c62189c1698b2f1ab6398c3f783250fe623ec38c8f030e56214c5358d490bda35047a18f3d1eae219401c878107a61b5c70d43d397621e246ef8dcb07a617d47998bb10f560bfc7b88fbf0f0204c443c862f0bf61fec7b48811180e3d941d685e710da0e347e3841b1116201c45d8f488daf1ab45af83f48073197c01c46018dc2109c5da45ff972e236a20ec41d1862026a146ca2905190a8615086f71e921d1c445441b9f7e3ed40518fc30df50c76462868e851b2eec29d831d18aa0a3410685ff08b22eda146c31d00462ec414688e7059214f415782a9189a0b5c6488bb7135a26ac1d08c550a7214f4585857f0dae20f43c0825102622aac560866d083517fe29c883d0dae2eda20dc92d0f16131218ecad500462ec4477841b051a239c72d88f51c363114164853d055e2c4c62682d719222a1c6e582c301a635147138ddf1bd22ec43c48dfd1a86388c3a08e67068a356c6a385ff0c023944731832511f620d442482f106ea1eac29c85330a7614f45858bb71dee28fc781885314d60bfc3c08bb51c62350409888790c4e0f4c18e88570c5e17ec56087fb0e56200c6a48f431e7e216c7ab8f6916b240347df8b45042a2d0c5b98abd1e923dc44ec8f51180e319c7b283ad1e66179c4368807071a222c40b48ef8afe2eda20dc02317620a3447382c90a7a2c2c10982af189a0b5c648841b135a26ac6418b35074224645478577176d106e5db802317620a3447382130a7a0b2415782a901d223d46268c9111de1eac07382d70a72))) (q (q (ReplayFast.packedGroup 6 0x2eea111c2231775325e087810b1a652d9e008800d196921365b38bba826f133c106813686eb21341ba42f185e20dd2428c84d10a114a6178885086af14a41ab43498a520d2242bcd4110ad324e6a08f4298ef35047a0431b86363512069c0d31a890d16734834498e337fc6a14c698bde2ed21cac20907292c7e5cb8b1e98132e5c6344bff99262ed2541cc7115051d7e64e875e860b0c145dd4bed98ee2eea46dc20517d9176e2ed8bb887a70f4c5dd47978f2e2ec23f4c8db1771159e2b387e8900708244014921828a24823dec4cb195d1b963de86e497eb153c65c4b2f827a2fd22d9c4430bd60f0c25480a5067610ea007c00f17fd15961018c0889eb13d45dd417f8aca16ca03ac0751771054e0a9817e93b72bd464b44cd899a276a4cac9ab1329290e5218bb48fa71f4c5404719965e2ed2306c60d0e3133a62f388111ec90cae585867317ba041a127c24f172e0caa3d0c51b0f42167266dc51b115a1aa416f432b849e03645858a4512ce1dcc14788d506550ca6194830a97a328b45e84cbb82b232ea58bcb170e3133667818f18819702540654c7f91da237c2ce437b86f20dea592ce4f0fe1290e7188b2e9077147c41d4a3b972e20ea4fcc13114751bce0028638860b0f3418243258de60c924f0c785129d274e575893f14b5093e5d8824f02b22ed416889ae931f263c63f8986935f0ae466c49a18cca16e4038494d8bca0c72495c2b904220aba452c2031a09202e16b87f28c571e1431547f38cee229433c47ef8b6e268237fcc071f7e3ebc319894c8c5307942fd822a8c2f18a43a242859e660a12306c7ef0c4e1fca1cfc3cd1885093e1278bb117762ed4301816102ca0c0c5db89cf01ae2612127c0d917622eec127880b1769093e5858bbb135e2dcc5d88bb713fe12a45da839f145227fc5da8bbb176e12a44d78b7307b2087c15c824f177627fc5da821f07b226bc5b986e101d2039c1ca8b5915d634bc63a86770c1a2cf430b89fb0d7a1bfa30bc6c90b3208ac3c289f88c1b24fc5758a2914861de45e5896704ce1b0435e86a30b3227844eb424f9252177423b82a905ae0d7c3e189b917921dcc10e824f164e0264202866912562e521cfc2b9040632ac306839f0dc21b6c36082a904ce09440b2830309860d9c451439f93fe28a44d78b730c2e1dfc3c2822b0d461f944918419073e2c9449f89d69017080c682460d93f61af43068a8c873f1dfc3bc880b10121ccc2c087290e7219dc39d89f7127234241cf461796e62a344e989f70012185c2cc4cab97162d545a446ff8c1a2a3230bc7390cee1cec3bf861718f9042640986ff0211329e0dc867696db2db455a49f993f227dc5464c9b8d7a16625f9c78517e5323e362881e83bf077c6a14c7b9e2e3522564caeb0f8a07945644c7786a6273a610c2f317dd13d61ec84f497d717ac19d84a917d60d7c5f74af1984210e2528ca5117752bbe5c58aef11ee2bc2636c6770d821c3a55bc6690e6512962528bc482af055c55b428d972e0a322b6c3670ad9088e25482230bb930d616b88268a23144438c48a395d633ba40bcbc905511e4e6a38dcd1762356c5438398850b0a142f3456f8f262ed228ac38d1f8d144e2548353102d0ade15b82b289eb13d45dd45118d761fca225c44b0e11119e16882c9055d089606e822481b3317406c44559dfe2dfa06ccbb501b22ec458585151776119c0b0816508aa14445758ada8a2317ac1b38bb709522faa22acb0b1146144c288816102ca0c0c5da8203057217ac63f8367176e15bc2c184a9144228a422a847b098613341f980cd053a125403a85db1152049c04c8ca101ea08da451caeb15b5119e5d880d90a2a2eec5da820305722c2c15782d705a2228c2f5877317222e2c15580e701d22254575893f16b22b6c24a8cf3176e0d9c2548c3503ca09440d48303104e288423d846707e62542451cbed055603a441e830311460d9c5758ada8a2b2ed41018bb1057203643e18bbb0556039c074851517da20f418188a3130a2eda61aca290d4618fc4eb8c351879317e1b389cf176d31765cb8b0b0ee61efa620c3c3028e10e25c9c21109c613845c9405986ca016261dc2670ee530c673383448adb15b42ee445582ca05845f7423388aa08ca2d9c48b0b6530860378bbf80be2efa60ccdfd1a852fe657a8adc97e305846694bef860633e25f6c11915d12fae19d830313aa33e25ebc58f1be92e4e41e82a887c30f8467b4b7f9e2a352206cc0d9172e345a06ccbb7176203645858bbb16fe1f0c0b281610606273c1b38aeb15b52dfe5dd8bb10c062ed2528c35314a12c66389862895bf2eec1ec89cf939e2eea1b3c36717752b2656d8c6d15bd29165758a4318da2b6a4f4c23917f208ea43ac6291c491fae199883c817f239405f86388eeb0bcc54640d981b22e5c68b475d84061faa35dc6290fd9184e1e185f1884a1a322d0c61d0fc514167ae8f5f137a08ca27ac4ad01ca1c8206ccbb1057203640ac8bb504060b44157446b8dfe11a63ae85a0849f093c0738c9b020d0e562f289e8861b02ac3a9418787163b8a06ccbb101b205945dd816106061f0c5da82031cb62c2c1868bbb176e12a45d880d902ca05841818bb504060ae42f28187179226144f4833308f610e40378b5907e62bac49f80750eaa298c4a880990cba2e02186cd051ab6) (ReplayFast.packedGroup 6 0x11840d08787024e001401286391b05085e46283271aed00fe10b8b970f061b7c473865f14521f8c13183a7042e00fc5cb86df0f062ed401b880511ce32dc32f87e30f662272131cb2110e221bc47387b515e6098c0f28ae11606187244ec87110de1ed45798cab03ca2d245708b4f16062c2450747b3875202644378aab049208741144217874e2e5c2bf80370dbe1e0c4738685176a00fc1d48805196e197c5148af30fc60b6c30e8d57168627143da88051afe20dc2a7867b042e261a3c1c565176919c6091806a8c6b242c46c41b38cbe19ea013c1b3004d0f061e089ca8c530ff4314461184122ed2076c4fd01da18821d3c0371776200c5da428b895e177c3c140bf85e61d6201bcbbb172e18445ac83a70afe00dc5a18b4904262ed42f782d1118a02fc1978d710d1d02fe01b80be82ab24f4687403791ce1b7c1d38c5517da2acc2548aed006e29da097c51f168502fe3088b59172e2d0c1098bb509520e9c2bf893f15fe12545c38d7119f60c9c0938aa10c7202fc052828b118a04bc0aa43a987ae357a193c3a9064d184656f8611074e2eec5ac8aed11ce2acc25483d9006e0692308c6eb0bb900de36f88e7006e11ea2b9cafd17a1156e3b28a5a874f2bfc49f83a71452197c4c388e70dbe063c47f8a76896b281c60d43b98c720ee4650449f826a075223ec15d113607521d3c93f172e2b7c4e78c5516b236145c18b43169221c45338d6a85b723a424f42cf859e0b6a193c32f0749050e5bf889d076e03f40a1866081b724fc06d41a794522f7a02dcb6900b5068636f88e70ae606820d2c8ad14c231d42ad41a191ce184201fc03f06c62eea02dcaff191900fe5dd8bb5034a1b7c473803f034213545cb84a90afe32dc04c821d00b62aba0d2c565176906865cb84a908fa250c5ac8b83034215945da41a191ce1b7c55980db1a1e2a7c54c88ad0cee1aa464880370fc628b451181a70342315423d41a18ce2166c48081a118ce1f220aac1a502a904462f484b481b735e432f87e2807f00fc5dd40bf955a303c10988e4816321745af8b4280d718e4035822c807f15fc058803f183a360201fc943170e2a7c54e83a7176a250c23e8b8715422e5c5ce8b5901b6084c06b8d69181e00fc05f81271af502fe08880be807f2ed4058803f01ae2d64254857f128635ec0938327115d0e9e47386df0cee197c3f140b181b621c44378943074d016e438886f03ca016c17980b1132a18d202dc7590ce6016c114800118de1eca31ac2290492147a05fc4a900ae016c18182290c6a02fc6b980b11802100c0d280a512a9036e3da80da84af093412b823c900b081467e40db972e036c579891b11ce316c32f880481b711f45cb8943170e2d645568b47135a29c4533860903ca036a62dc8e718b5361657f87650929360e3108239013232da6c0c1730a8935fe0b985449afb02d460d4d7b95da296a513c2f30749127e513849e900b19ec4024b9d934e2e726bcc65f14522d6457f8b831756261c0f78676893f2e345aa878e874f28a46b7428b845a0f5402b83a6850f0a2c143822c864f02c43ac4091864e127a035c09100d5108e52d86150c7d108621184210eb1195e32b867305310e4e5b48392929b25345da4bbd9c462ef455f4d758e8630643c44d73803e35ca23ec47d1775048e13b81228c6b18d46ba4d779ae21a3a6bac68f1ae7030c3464d7180ae35b61d7829888fb0f645da847d06c61b7c4738ab310062bb46b64d6f8cbe2bcc0f289889adb12a453b847b14623242091c1230c4111f61b18ade807f016c01f427d895211f2003c27d000d35ae0f280da9ad331544e74d3795d634da6b3ce4f0689359614787729ac7196c39b870a99030b24385420b9902082a422cf1910ad0e5e1cb88449ac32ec42a88d5d97620ae46ae4993927e264a6afc35f151d357609281989ab332a41298c9895632ec42a8812515612e4e15c8b929aaf20f422c4b959aae2e52054c303015127e64fc823088ab2edc77b83b108a91afe0f286be93ab0d7c4ea4d579272254223bc4ad01a211da6aac6c11245354e15c804486af28a466b433f86ae0cfa6a8c5e507f616a26a7c2e51159353627384e51a992ebe1048bae864b38c4192424f8046093a6a6c83d19cd352e17989e7087135260cf81750c31013e0278bba9a8b04b44fc4d438cee0b7a57bcaf71532298a6a0c2d1135d34fe3e983aa996b059c3014c2394ea208255bc8fb1e05032632480c8918323044b042e58d5228144eb416382c60b92297c5b9078e14ba46dc2b9046d1bfe5ed86fe913b3bdc5db8eed19ee3bfc77183b116fd0e4e115876714b50d261a48392906f20f465d43e18bca0f821f1c6a30c7d093e62e824e861720dc41c8bc6829b053455b424f97622ed41278bbb1452087c2f1893f15d62c2c15c83e30572087c5db8c230ada03a4073889d196a0c2a1f1c3e317260aa446d8b59175e20f431f80010d46099c56d43e38f862b6a185c0e707c620f44c2830a9a77052438943e59e3231da1f1c3e307ca20f440b4d33859234ca53dc15914f534e633087009a670b5c15744a7859a129a694c1591255347e7718cf698b3204462c4cf99eae3da267bc70118f63bdc3fa4cb9827a04a45ca4bd797ae37ca65ac16111b532be6f982e71be917765dd84a90bb9208e334882293ab0f8c4ea456d8ada)) (q (ReplayFast.packedGroup 6 0x271c1e741b5801e2ec44d889b304ce06d45cb890b13fe147c62d41b5801e2ec44d989b1036a1d944ff822a836b2ed40078bb118aa080c11081b5136226cc133800f17622bcc32f87971776321407289ff01d613b41288765107a0b7422e8265038e23e418c8b29169a18243fe88010ffe160425787f28633003c5d88af3136226cc133876505ba197c3cb89a71772321462a8fe1116a0c6433b89c30d6e16644f6847d0c0d08860da89b11366099c579865f0f2e32145e082dd08ba099415682ab038e23e416985430ab216ac4ff84b909da00241108b29083d088652d8a61116a19dc4e186b70a56163429286d915c208844b689ba895f2f1c5048a330bf111f65038bb6836b26c44d98267001e2ec4579865f0f2e2eec59c8b23036a03944ff80eb09da1d9430488b505ba1ff43ff87f2836b2eec7f081b506c62eda0dacfe1176a080c4ac8ac715a22ce46c3800f176231544d38bb9095e197c57989b11366099c2ac85ab13b2262c25c84dd05920ab416b82d308fa06d43b286090ffe0b7226ec26717622bcc32f879708ba1d9438544af977603744ab8c4c87ff003c5d88af3136226cc13387630cbe08ac0f286dc83070bcc303415d972e2b8a007c83717763f845db836302ba26c44d98267176a269c5dc8c8518aa27fc276825102ce080c15c847f0dd231544d38bb917763f845db8363136220dc4ff847f136613b40ae8267176a32145cb890b0dbe147c6598d3107fe26c44ff89a717722ed428f8b971366099c4858cb319fa32146988c5b18aa2eec7f08bb706c60ae4101816709da09440ae883d095e3f844d38bb9136220dc4ff851f0dbe2ed45dd89b309da2edc1b18c8518aa13945d787851946181c46089ed0ec219dc00089ff16e62c2c10f85990d6e1af4133822b0f0a18ac2dc82b9001e02d41878be7191a2682007c9ff00021af4115878504ce1adc5b980091616003c3038a9317460cdc4f28a99153619a436984e51216241461d8a7b14922e2c41281830f4112be5a386af0aee2fdc19a832d03f201c21ffc5ab08e612e425786570da6278415c820302ce0acc1668cfd0a3e09441b1863709ba281c51f83ff0ca2191a31bc637011e08a40128071000a29341184637840609445f088db048a258431b8777045208c401286f293c32c2c4f046e9935e0aac4b582d705aa03ac41e81e30dd2281c2aa854b0c8e32842df8afd06322ca420a4afd824e1d9c11e41e38c0e328c585842913da26e433481e2949b1ddc3b088c083f3242c1338b0b15fa1e142148827024e0a6c0fc819b80ba066a41bcfe1176e31546b946af961614663c28afd149a2a4a23ec5190d6e1aba0aecbb71b162ed45dd89b11366099c4d38bb9190a31544ff84ed04a2363409d8fe10afe0d8c168815d1a82080c65d883705722e5c28f8bf7065a32cc6988cfd00e2005402b847c9b1b3f8462a8d7313fe13b46c5815d176a32143038785161627b44f885190cd2350436f891d1745362e7f0815d176a242c6a04d898f0e246a43bc08f040e08da2c3cbb115e6197c2c341c59f5e07122e1c2c90b8521ce43b887305bd08d609285c7046a33d25d7c5e3175d361e4d38bb918ce2eda0e2cfb30389328e0a081311616328a398c67704621adc39846e997ee28fa340c66d0dd21a026bfc85d16b62d1a0e2cfbf0c6607126bcc363176d1c2e11581e50d8219544ec86770e1535de5d980e701d220f43c388a08ec72ec43b18a6c9ae735cc5dd49578a86255a3c1c4c906c61e0a6b9c3631855311e04a8238865b0c3c196498d988e2632204cbb90b720f342044d6b812a110c2064d5f8ede2d6c45a427184e22ed26abcbb709520bf25d5cb97155d125e5d5849714c5266e3da899a9aa717f47b4441f8eca107a698cb5d0b722d1a687cbb102ce354a67ec20305721992322cbb7097219145ee83a299e3059c4b58bc50c8e2442646c003174531be3f187110e1602645188408985734c45dd4c1d840605b408e889e98372bac3414c0198321e240ef4b199bbe2ec46e5878916312cb610885b91659181e585860697bf24d45be4bd1976e15dc19a8758911b21bc20a4689911a1a225c3ca43157d2d567b385e683ef21740fb4b51831e270a5a7c2c911ce023c0b5804487670ecc65048db824e236a58bc76f044d2bf63c288c0857f0b2415f870887d30fa46784af986ce17d256fc67305f929ce37084c294e312a419d806e94cf0d9c67f4a438686206c6f48c19148528b632f8aff0fed288e51482e4941f29cc7df49ef8442283a4eece31162d186e514861a93971aa413149c5972e27ba359c6b3068d0e765db839d18560e8a3cec08f0f3925565a88bb10f1123fe5d882c9024a064a474c12708c122be1078a96807b2ec4162803c913b20f410d8cbc8ac323b45a989dc86e315841b847d9879a32523d9c55714811e0e2a88a408caf12e4258891c874f07943ec822a806f00dc1b18bba806f0e9c01b8b970162195c1d38037172e02c45dd86eb08b1195e6b4890e84c728a432f8706806f00dc5dd403f96b22d0a01bc7b5074e00dc5cb878311ce1b7c32f87e30afe32dc254886f0d4628a4579826303ca227462a8aab137e11ec325837d0cad00de3da8783074e2e5c01f868511ce1b7c32f87e3006e13542698cb71aae2d0c5aa861d15f234f40b98099176a080c41b821d107a) (ReplayFast.packedGroup 6 0x2ee415186eb052e02540ae83df11961ed45d8809719ea026416f43df9776011c5dc815d012a2e5c15282a30dd60a5c06e83df01320b7c4738bb1024a0ffc518858d0aa21de21ffc3ff095211ea1ffc04707862ee21efc5c719ea23a411b42e788c2049c173409595d602520cec3df1929025639a879117761efc3ef82a50546011c5dc8909107a34b43c5811b078612a406e8b97052e242c0ae8cf513c2026404a8b0b138e2ed4413855107fe163c0ce8b4f109a198c69a47df854a0a8c3c88bbb008e2ee4484883d1a5a1e2c3df87350e6e2584485890f0fbe2ed24b0c2a3008e2ee4484883d02ae2ed2487cb0b129d242618b83a8909b12a442647df854a0a8c266864b10791e465d888e7172e1bac557887110de07944e2470b8a9e008c2a246dd8cbe1e42023cbb51776039c0748697008d0c4618883288d33052c3f1469787b20e52173c89f1769011e37580471762239c5d5887110de07944e24073895211ea023c0471a4a04945cb8bbb054a0a8c14f86eb052e1efc4ff869712161efc5148125172e0944696890915561e2c5858779104e15442a28023128601cc08a8967111235bc3858ae11ac2260461f82e680e72aac0ae8125172e157428f822b1ac234f434c80728d2f20f4000855d0a3e1a1463487790aa2151402280230622236a039c0730b1d159e5cb867f185e232428f8b5d0caa314411b412f86223322023c2a3054a2eec5ac80470ace04945cb82511a5a24243c58b0b192e2aac4b3812e8acf243c5db40478ac604945cb8bbb054a1bac14b80471a4a2eec07380e9054a0a8c3758297176e2ed446488d5119e04945cb8bbb0d2e0c0c6968c1d0f162c2c5708c97104e159c28f87df0fc62f3439a82e707ba222234bcbbb0952158c176847b045234b460e878b16162b8456b8827198e008c3ef86d0808f2edc48782510c6a064c02386dd15561a5a487c0e906060bb441e4909913e2ed2368c3830325066e02f819a8d2f2d645a14117822e34aa34ac6ad1639192e08e8ae88a072ab45dc43fb833e186450b823087a30f1c212843a86132f9411483fb05db0c5454742e9945224fc4d38b591a9e298a0e1c1c3130e165c34b420181ba03ac48741b78ede2d6c4d68c5513562eec5048aed074228bc368895315b62ce45c881b701ba0c2449f8a6504022edc25483d105da24944b1864b03de25840dc82310d561a4c28182e90ef90c2662a81b717da2eda0dbca2f1776069c0db8353176d06de5dd8c55036e29cc2548bb6836f2eec62a81b7145611ec2548bb6836f26ac50489ad145e254c59c876f06121ab45c883a115da2b6c3688b5b12122f543298961036e19dc49e8a65040227ba281ca650d2a07d42814a2f98aa317c131430781ca0c1a504cc5504c627445db49fd89522eda131c90f11ea1ab462b826293bf2ec432f89de8af32c442bc49e58cd220c4209428b85aa15ec14545f38a9e2c2c2f94717908e1c5c4aa49e1983a2ed24eac7ab138f2c2c56e45f38ac62bd42f98bb093770594301403f935600fa4d2cb5b0ca1268657f8b168ddb0da4376499197760d8c2ee498d84521e1c696498b87b232524b6c76f15da22d24abcb5d16b227241e68bb884df0b5c137494d96160bfa37fcfaf1eae21946a986fe8dd32ee41e186e891ff179c2fe8f648197029406548db8d1e02145ff41238406048a460c9a71581223615182970475158616485610326049c24a478f94522d9457d88ed0f1d1846308894c909717ac5f74837806e2ec2402c1210226049c4b04801931a2642255c4ab06611a362f2868c8d3b13b433f43478d3a1ac41a347fd9af2355a3fccbb5003a0054101869084cb0d0c13247498b8e311a1ccc74907322ec23dcc693145611ea3d0c62717691d8e16488e305511466086851886370c6c6f980d3058637346e58c0b1be912765dc8a2b093901263318048842f085c5db445d982611720d0c1a117611c365dc8a2917291c2e4b189fc8de7136c5d7435d86ba290a0a1c35d170d02a60a18bb6801b003405446d796d21b5a2a1c2070a85057642e815c8b87239c2e146e99ad62ee2366c36314cd158647388fe89f728bc2b040ed89f603b2193c327176d1ace6b88bb686af0d5c5dc439f873e2eea34dc1411971195e2ab8bf88bf726942fd4651968e32145a146378f72223216dcb0105b5182626a8804817f12e405f415b86ca056a2b9c8f90ae517e65ab8aee894b13844ea41df9aea077a087c4a5188100ee087812116e600ea2f7c01f003625522d5c7ab0d99163638682c9178515662128d0a8a8702ac1e7452b86be0d9410d835f130a2f24669407f95e61eac56d402d817200b403f4043874a010c3ac4525915a08c44a48b8889bb1a6c35944b581321a8c20444af96b623aa23ec84b028d072e0e581cd17062c845c440818102337a22ec291053a1fe21ffc5ef0f3e2dcc09585f087ab18243b28a61116a329a1b6cb5319950cde3b582dc86332d845b28bc684cb0db458c42219afa12d20e3c3d5036b2edc1d18bdd0749069657681a483072db454a400f836a0ffc0078bb1176a2eec4d38bb9190a31544d88fe113fe13b4128855d04ca2edc0e3883d1aee0c5c5038182838f3f841b182c90b8e080c21382ad0a82071c55d8317140e0882132c00f176226c44ff84ed1366099c3b2845c84430cdc30341c7811e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c611886770d4e0b7a07ec0e50dd603f44678d4481fb03945cb8b730dd60a8c0238bb503c6037419a8d4706862a1c6ad881b050230040698e291332002c424810b1c620a7c14b85670e320d141ba840d172e078c5b987d90dd60a8c0038bb501ba000c07380e902160a5c20481f9013207dc20481f901322e5c001813101ca03740f1810b176a025400382a505461bac14b89b313620a3c6b18a1b118e0e7c5db8b2d0fe620f4366866701f907de5ba81f716ba2f4c59685a9111a049c038824d172e358c23088cb0cea04d41878329176d10368068bfb0cfe26947b88b5d001e386c31387ed0fe223ec5db8c670075102608581e30dd603740728335172e05745b987d9000604c407280dd176a025400382a505461bac14b8d310812231c473839f0fe62ec441e8bb70cce19941af80fc881328c439b80030cb61c446378099165a10340618070866b04c42048a3a83c7078c0988bb90dd62eec06e80e5081228ea0fcc131012a1bac06e80e50896231c39b8c030fe5078e5dc80950832078c5dc8b591772269c50041e389f608c2085c0950dd62eec07281e30dd62eec072890b0f7e2ed404a8007054a0a8c5cb84dd176e1bac5dd80e5000a2ed41518007012a102c0ae8b9701d21efc15282970d9a12d441e83e700020cd45758aa503f205745cb890b021626cc35e8871163e157448988a71762162c33284b9008601c20fcc9ff082a147c2ae8bb10cca146464281f9033914665dd80e50546001c5da86eb012a102c5cb88a7139219fa26ec7f3176e19cc25486cd09ba2ba409c817d024e118226ec83d17a231720f1c1e316e6328a0f1c90b1a8a1fcc118890b0cda2c2c3df8aeb16e613740f18113024221bc28c8c0889bb2e5c2768ae112ce13740f244fb97721aa449f8a2916b21a4a26ec51f09b912d6574813902fa049c2304415907a00040f286e5045507be0f788008817242c6a28bb9134e2d6420c870c84af05f408c8256876f2b8457a8a3e873f2e142c7432d8dba2ec2174c4b9073d025604a8bb4833b23040ce8bb9065a34c4038413586ce0dac67f4095812a2e5c68b40b5826a22f204ac047000e0a8c5dd80e901ce161c575812d13fe184c174813b172e19d404a80010a3e2dcc5a080b509d90ba648589ff0c261efc5758a9f16161dfc41381bb14be298449a87bf172e147c20a89570d3903f60008b730a3e20ec0ce8bb91a6201c41878328816b1d843bb8cec812b0ba43798bb880d31954034403b9e6a3bdc78188530bda2ed45db8bb91dc63bac5358eff18ee231437f8f3d16fe03f41db8070800f16245cb8aeb000e23545708b0a800f102c5128007016a13ec2c48b970e5e0a8c37582970ca22d345e98099012a160401d8d37160612d22c4cbbb08160d9c4268bb68acf18d43c944b586da2f1c46f82de881702d45cb840b16ba1944438886f03ca30bc27686e4881702d45cb840b11aa1f143e3869c88170a8c14b88e9000e08dc04c8aeb081602d45cb872f054a1bac25a8ae10b1a2dcc2c08b0306da19445a488c910de13b432a84c0800f011c5758127092a001a25ac5351a39102e39786eb05460a5c47480b5172e102c5ce800716e6259c4b485670a3e1a744d986510d5d102e5dd8b9717ee345a05ac0b51775102639b812d119e232434c87f285f30d9c52240b5972e039c07486491a2d001e5dd80e901ce0be43248007119a345a003c8e9000e2eec03d8bb901d20f9c073802b107a02d405b82f90dd60a8c5db847f0002049c14f829708c2047c2c488d5051e2ed404a8bb7013212d42048463081516265dd807b01d2039c41e82f90c921bac4858001172e2bac46e8ad912d2147a205c5df0b120cc2204cbb7177216e4204823b0816118c2438ca1036a0ef4062807085f32eec3758047000e1cbc072807b177203a41f380e7005620f400080b705f212a45db42f9972e2eec093847b14622bac17c890d0cfe19444d9828f0e62079431b4731969a13ec5758b970b0233fc5708cfb160619cc1b688d1124e13b440288c712021dec6b18bc714661cc2486cb9710de21c40f28d3716151cbe06e8bba867b079460d4183976e3bdc6548cd8800f1efc0038bbb17ee2e5c3bc400797762e5c07286eb1216351407380e9161634bc3df8581000e242c07387bf04a20cf441e802b176e19cc05b84a90eb214e43bc4007800e042c35e891d11921a74324890d0e5e060a48ec11502161bac58f400781ca160447486eb1216351407380e9161634bc1518297000e1efc3248778800f2dcc5da8ca30fe608c433b866d123a1a74276822b146623245a4800112962d745a9883d152a2a3403d859d0ffe001a397c73b14661cba0c1c8df18fe060a486c949046219dc48684dc800f001c11e496394c6318452f418383062b72474c85d11d125863b787f6921f242c6a2490d93e227b439748e9972e2b8a2c0cb79121a2c242c0445784ee115a44fc7191c61184e5858d2e8103020441e4047977603a402380e7172e1e1c68b45a18952184a16dc65f11ce0b6c2d041c7976e0d4c0e347df89522c346858c69084a1a145dc479198d2321a05cc7b518b500ae05c802b045116de3df8b0b15ad163e44f8bb4808f2eec0238bb706c62e5c68b445f9452117a1ffcb5d0b6e2d0a1efcaff0ede29b204bc54f147d011e0238bb6812b26cc4894047808e) (q (ReplayFast.packedGroup 6 0x258a0e9c56f157d02f605e80c30871073e6f48c18839313140d741c7976e007400f81c681c3239407041bb978a2a8423641b3887210cc25c87dd176906361b1818b972e345a050c2cd05aa2f1204bc4771775024e1aa8096810338f4729407995e606ca036c06d00f210d2014cbb709be307c1b4802905f901760e4818b17760394485808105e6001c15282a3053e1bac14b87bf176e12a40dd8b0b00ba31a45428b6b14de2ed40498bb50af22e5c3df8bb70d9a12a448582f30ce619b43ac851f0aba2c7c299808511da237c05080af049a315421740a1976e12a4179839d0b32162c28e873b066a19dc37c86b5156a074c0f085a1075e261a049c81f0fba078c67d405d83762c2c5dd8b970f7e2edc3668007095203940ae81c90316242c04082f3054a0a8c14f86eb052e07e42bf85330a722ed44dc805d17762e5c3df8bb70d9a001c254815d0392062c04082f3054a0a8c14b80930ce619b41ce87590a3e15742998bb513161e440508bb10bca2fa421b8b5904ae01dc5dc883d0cca07343ef409383762c2c5dd8047172e1efc5db86cd095203940e486eb12161b4c04082f3054a0a8c14f82970a1a06340578ba30f161dfc4548bb50cf217a40028271008615ac049405d839e19cc336839d0a3e157458f898b176210bc64480af0b32162c28e86770d6a199446d8af100b907e648586d30eb2010c339850d031a02bc5d1878b0f0a1dfc13880050d85078e0df8268839f242c647850c839b2efc02ec05d0f3506ee6608bbb03762eda0e4cb970f7e1de20ddcb0b03f1062e04081cd067a02044a386eb053e0a8c0238007177603740728001107a062c0e782f3172e1efc5db8363095215e448588dd11da237c0dd86730eb22ed445981c90e7619dc0f18839060107262cc80af039106ee39686790e761dfc0dd81e2867b2e5c2db43358efe2edc3ac839b060220e430e424d89520726527842f17720f6455641bb960e20e4415418b8392073c0e6890b0da60bcc46b88d511922ed40c58bb51216193c3ee86730ffa09320c5c9470b6e2edc2548363031619cc3ee872d0cf2095419e804305ee2ee45ac8c0f12a210c4227808883172edc1b184a90da61d6467d83350376062c16f433d8afe0cd20ddcb0b115a06ec118433596161cd433b88ad03770c044dc81bb1642297217cc36305f10c9e14781e519fd0c8e4278716861f192429742f787861562173cb971a450a262548326838f12a40e3424d972e21c4437833c83f702140fd4093800a0d8c254863901262ee41e1847f08f6121c650409396b2103c63a812715ea055402240858126021445440db91ce036a0fbc3631099078e2cd8bc7169a2d2a0e8caed09ed072e576857083332d64598408181022eea09ac53515ea271a040cb0b026a001c14f86eb01ca072c04080e701d22c2c09a800705460a7c375851703ee2eda040c199151a2a446348a9d0cee16640578bb7161a02020e5c0e701d22c2c3df8b97026a001c151829f0dd6072c5fb85170b6e0d9c0f18bb68397039414f82a3026a2e5c375890b0da6039c0748b0b0f7e09343398bb709521b340e5807b045202dc3ac85390ee5072e07286eb053e0a8c0238135121603745da878b11522e5c3bf8b0b0f7e0a9414b81cb03161cd42cc86c5051231a42d28b8905be23245a08bfb03a20b9a0e5c6eb12161b4c126866d176a1dfc2bc8b0b0f7e2e5c11888ad000a2e2431c8c6916d61b142cc87390e762ad456e8ae10a6a011431a81cb0ab90b9e5238ae0849b2ed40c68729115a1b146348b88826b001c02382a505460a7c37587bf161609345cb8199176a2eec07480e701ca242c2bc82f70f1604d40be879f1762049c5c286e315da1ffc419818d0e5a0db43ca41358f0a242c5dd82290606000409a82890d0227f45db851f045611ec1d483330d8e0b9c68542f797760394375890b0da609345858199172e1efc0038a8d152231a454e88ad176e19dc2cc80af0d622c3441e82510ee10b9e1f68bb885131e1436986c518d22e2454e88ad0cf21ac4144424d976e2c2c6608bbb03f3001c151829f0dd603a407381f78f7e2e5c36681e38952242c5da81e30fba2b7c3b941e38c9e2b920eac5e1175906760938a5e83332a7c3bf8a9082072ee45ac893f18ea2aac0de8cce8123001c5dd84a901ba03a4023883d06060ea4199847b1a16040c1f680c3019a0c8c048849c821722b4118893b19e503f6575838907161582050cc690bca2d1a04ac8a904f22ed201dc8b914ed003e4a48d011a120bda003cbb5001e001c1518b97177600ec46a87c50f8e13b45b980fc8077003c0858bb70b0a2eec07380e900762e5c5da813b012a001c15282a3053e1bac14b86cd1216057420580a10546001c5dd800f176a0a94438886f096a1052050cc5b1762199433a8b73033a015c0ed81d48127024c050819881fb2d044ab8b4a807703945dd400f9776078c023810b1c622ed400382a3053e0a5c06e80e51a8e356c1a18a871036034c140800b180238a44248999172e03f470d8d070c4e0d145b9837503ee269c4d8800f1ee214bc8068bb718ce3b8c420803b01ca03743c989ff0ab900ee3f687f1007634c448641f783c6001c5da852f0546001c5cb810b176a0a9433f8131107a00044864131816a0b9a07ec8e3012a03f406e80470dd62d6c0988141123d) (ReplayFast.packedGroup 6 0x22bc1068985176d05361d08ad8826b077c0a48d5b177612b41a18d4701a21c8a081c6690f4500360ef83431a8e2eec00681491ab603442568722801b077c0618bbb177226b44d589ff0292356c1a18d4701a20034081835f176d00365d880d1045609445db805912fe08a4046800c8263250c31f412b91ce27ac05b4103895a0f5c26140fd97722d643d640c383be05246ad83431a8e2eec382870301a212b439185da817f056415840bd90e2224a05dcbb706660d843ac40b79bbe1e240e740b5933230c201acaeb126a00d204ac96717bd02465a8867a810b2edc254821680db0ae440b406782e232f2030ca31128901762b485751789004e0098bba806304a432d81c3130e0544410402f802a0074038401380262e5c585890b0dd6236445d887110de0792009c06105462e5c58587bf008e019c48580e901ba017415286eb1762004c62a83d906060f0c0be8bb90f1605dc40f88c90cd21c6c16f86a9115a0662009cbb50c4e03746a383431036034c00580e51ab62a1c1408c011c52212403382651c4a1d0400380610546227c1a2837502ba386c009804700ba12e41528297053e1bac71887ed0fe200bc634803111f607e43df8b9713b60214036818310ae3bdc654818d0c663efc7d78f491ee211ec3bc89ff15d601dc4b38b1f0122319c07e8bb881233b8c7758eff16fe324c7aa886511222f6c603886d17363f1c0488aeb00da2ec45ac893f004633ac05e81fa81232ee4540852f0bce40340e2403180c22e5c152818d0062001c14f82a300ba12e414b82a51216019c3df8bb500c22e5c0c6802f18d201b45d88b0b0cae02440be81190f1604ac40f867319120a640cd822c8063151468b402f816a0a9400987bf176a01841518b97031a2ec45858a8d0f1605f40178657012100be5da82a3053e001c02e8297054a004c030818d016a2c2c546878b115212e45d8817d107a0ccc6858a8f018618e413b8095039a0e8c01780310f3502d6003805d052e0a94009890b00ce1efc5da82a3172e063458584b9053e0bcc68580b5176a017425c800705e6342c14b82a5008e1efc03082a3172e06345d8829f0f1629d4454809502fa20f45478943018618e402189db03f62bac0ce40b5903e19cc05f83a313b602dc3348c6905e612e440f894f0ce6094c05f83a313b6031404280b4816f02140368c89039a236a05ac1cd0459019e03082a50f7e2e5c0c680b5176a01840098b0b054a0a8c02e829f016e06341798645038e019c0e081bf017d02de05b8333026220f205bc18d0c8a071c1d78067016e0c7205ac77913fe2bac2bf854500ee259c2ae8bb1176a018415180b5012102de3c58c691519020e13287ec80db2ed4052806d04d901be19980bb1a1501860308b971a2d018629c806080cf2ed41d7863911510186575806700c202dc0418061065e2e5c03782a505460a5c14f86eb00f6057455787bf026a2ed431a866b010a3442041c83d1775019e5cb8061065e02dc02382a300ba0a7c3758bb916b231d424a893f024e298c57b806717760374014878f1196232446f88e7138e2ec403e84e70d0a2ed44548219022218e413a827b04b2191c68740778f7e2c2c570406f90e221bc46a81e515c22c2a033c83d1775018e49d88be80c301bc2d28c6900ba12e40038bb517d22eec081806f176a2fa42ec85a518d20a8c14b829f082e019c030801f00ca2d6c42e8bfa80c3007c00b8bbb01ca03a45da804700ba12e41518297053e2ee45cb8d7f0d0a235431c827108ae1b34041847b0eb208f403080f500c61722033cb9700de31a42d280471afe001c20b8bbb01ca03a406e8bb517d21764009805d09720a941518297053e019c5da82f700860632033cbb90d0a2354366875908f6010c1d280cd018a08b4138807700fa03d42e485cd0b9e019c27584a300c213a424e81a3006e0dea081c43718aa0f0c4e685f680c7172c0314065976a005c13b806504e101be03780e5177501be5dd8b97029a23240378c5507b20f0c281406f829a2e5c46586cd118e017425c80070dd610bc0378439015e072c003805d029a2e5c46586cd11c60a8c14b829f097210e4021810283972ee45ac8bb900861d641d28673018a1ccc11687370dea09541198c530f71053602e84b9000e0a8c14b829f029a2bac0238b5901ba1bac63a8028829b2ee41e18439031a05740218103976a10fc2128bff0c720196041823d07f208fa014ca29127e22e46b181bd0461004e5cb801300520a9468b8065020606345dd410396161efc1db40659a2e15dc014833b00ba12e4151829f06ce010c1d28065176a1a442f58139018e149a032c83d177500a6003833b00ba12e428b80650052345a06dc36715ea14dc341401397760f5c07480e7002608843df87788027040c0238bbb000e0a941d4805d09720d7c1eb847b0026039c692833b052e1bac3df8b0b198201bc05980bd1772072c5da80db01221de43768bb08207040c2f58bb48207001c5dd80e506be2c2c3df890b008e0ea402e84b907ae11ec51886eb161a02cc0578bb5029a040c5dd835f054a2c2c1d4805d09720f5c23d829710de18dc20f824d024e0e04368410395d627fc08141cb89720e041b98383147e072c0ca808b045a00c4237424d854a09440908113012228fc61d41f990a63bdc78141e386861c4a0f0c93b153a))) (q (q (ReplayFast.packedGroup 6 0x1ae2de85d90a8e153465082bb02460cc4076811d08da08a4226802500d50ede35184c087670b5c3c043af8bca0f6421a402582f6009210fc21f17490e8e1648d82866b21d451e828e85b313442a242c597622bfc196409f855e027c2ca423387b60f5c16c8213046605c41624233976a08cc5d88013197508ce1e18bb905b22e5c4378871006e08ca16cc3db07ae05c41e18bb907b20f745568b9712310a0e1418c1918e230340f142c581ca0b6415342c3846222b429d41f18c2e33941638627066902fe16181f10292372c6ad8d47058a02fa17bcd5b150e1c7200cc4a900320cbc17b439f86ce11ea0eacbb7065e07521cdc1591a810a265db835305110e66585857f15b90e060ed81d70b410dee57f896486f3226c223844d18d50dce5dc8b690f910db600982b286d30d841de863886c30ecc1dc435d8efa270a1a8c2a513310d162f78d58839f178c10481ce868723d44ef433d83c61aea043c4bb010d0cd671786ba86632f14650860e864b2ed471886271c72359a18ec2bb0406238446483ff0ce10c6e4818bb88227044c60c8c71181a34ea18bc1f11bd231c405b8dcd1a75082e5dc893f16d2082c03a40b5907e02d212bc2a3054a21244cc8256850307c414043099e3631da180cf1b19250bf678d885685e33c6464941f991f607e2176c8fb1e090bae42081f885c7210478242c79ca22afa158c31b1c4d002e18d800a81a7034c71342a581a638a2151c0d300150a7e1cc8744852f0e643f6428f87323892141c3430e8505261a1881a822705243a1410d821a04840898b0b020d096609e825884fb234c13e417d8f5e05f20c0cbc9030109d61fd8bb884e30d74192425584aa2eea10bc217177109b61b18a3881870d8c061402f803600ba102c2050c9509a61a882ec82030b5c05781010e6509964b385fa84b3270c3b487f6816b212405a425798620bc205ac0b505e109561ad847483e3052440d4081976a38c4313808082bf034c0058e29109103d65dd8267098611ec128883d02ce18ac07a8d41176903d615c87850eb6049c0b38b0b176a057c10189af0ce6312c4b582d5176e02ec4138333151e15ac29981f11a16100c022823d01ea2a9a0afc81f176a0b5c4d740e390063eba01dc03b135626b41478b3b1776038c5db86cd0bb9038e01d8013176d00ee01d825502be09445dd89a718aa2edc254899106c6039c074883d08f619241998bb506c612a410f828b1a16354406680e301ea33c212acb3b135a26ac133877883730ae4263415f93fe2aaa01dcbb71762095c5dd851317760d4c2548c5514e62eec1a98bb1167626b44d5825501ce03a40af8309074200ec57981b882bf2cec4d68bb113562cfc5dd8c5504aa03a40738353095211ec5188c9119060e8412c89ab176226b41d08c83188a194c555825106122bb43b28a61184a057a12ccaed04b21d941ea8d7b137e1c3a12cc9ab135a2cec5d8803b03ca254a0dcc25103ca2b6201dcb3b135a2eec5db84a918aa2ec412b8353135611ec108825501d2039c01d8bb702f22aec064833306e614f41d2403b977631544d589ad16762ec45db82550952095c1a98a7317da039c0748649002611ec5188c8300760e045db8bb104ae31544d589ad167609545dd84a906a629cc5f6847b01ce03a43248a31166e320c064870b04a22aac329802315da15141d083790cde0e9414182f306762b2c54a8a8d03722a743c58c6d0f3e26fc12c403b8a8a0e84585857f0076200c5da403b9922055457687811a6600ea12cc12714b5095e62a89ab135a2cec5db8bbb0952095c1b1847b146226b412c8803176909666c2893f1add095e1d08773161509564c885dd06ce294a126c9a716b224fc511414f88521e14413814f129d08fe48d8836846707944cd422795ce1d5a110caeb044d05ae0b5898c81a3007c06842198d1211a210bcb690a4500ee559803a83f72d6c257823118f22cba0c7c65f031d032e13c84430195077e0de8d4883ab2edc1da83a4839f16e426d85a8839b31ec77b87f48397160c19841c592860c5c69041c19a4207920dfcbb9134e28320d1cbb1057219f20cdc5c5058e121c305418386b615120adc4db02b5060610d8cd3045105f6437890b18b5056e10880fa829b29a4611413594221c3a098c73911e21a52095c013197503fe7ae8a151ebd03ee1e381d481ef2ec457682dc81b73bdc5db81f910aa1bec42040d180320cbc1e840c386ce306a04bca990e3d02365dc8131049d021e171833080b30ed41d9400d976e00346e68dcb0fb637d460c88e7150e2eec0618bbb176e00346e688e71b960b240728097016e206c1a18d4700b203441af8c1712fe318c5e4810101fe0604046808708ca03ea068cbbb176e00346e68dcb11ce025c05b881b0686351c02c80e5185603445db8bbb001a30ac1068dcb0686351c02c830281a32a2c18140c39ab6052440d80b70502351c06e815b17760564631835f10d5025e0ac8918801b030c0ef8bbb001a239c5d881491ab612b462a83431a8e03445cb812b0e46025c5dc80f71906059c1838ab101b60bac4e9412b8686351c62a8b970292356c25680d109860d9c2db400d801a030c62a81df0292356c1a18d4717760b0c16480b7025604d45dc8af3029a05246ad84ad0686351c1b38726829b12b462a8727135a26ac068814d1546) (ReplayFast.packedGroup 6 0x9403580370092011c5dc83630a8a008c4a180cd0f5628fc5858005095202e40238bb9145201ac01b80cd004a0014024804717720d8c2a28023147e2c2c254809f01ca009403580370092011c5dc83630a8a008c4a180cd0f5628fc5858d47000a12a4000833307ae0d6477182010cbe2bcc4ff8e1b131e200c8068e3100161dfc17f82d70359002e7998e5b029202dc15287891bbe2a1c6ad871d10ea1d046188ef7101e07c47758eff0612002c424837505d617b435d80a91e7a3d5c43286270cc23dc41b18a3f1f7e1eac2a28b0b177232643218601073a20445058f6b0756179c1d6838d1f8e221420d82a11b9626bc16b8781065607b44d68050813f039c074822904a2086c07589430f562ee432f8af3125a1e2c05e837701c20b5c625809f104a0b2441989c3080232dc3f18b6b0d46330c4da40e1977227fc55587ab0f021314339839d05e62654548822b03ea1a8c3e540bd8f5606b42d383b281731074213859505ae1e0405c865f15e613042d386a30f0a35ba05cc3850965014635180fc809300940358037019a011c5dc84a906c61f0c0bc88d3009203ac41e833307520d644a18a290cbe324429e8b0b131e0e9405d86430ce61b3a024c8d309520d8c26140338bd20b542bd84aa804b00141b180dd0952130c46982bb055500161b1801309f2011c5dc83630026116403580370f4e12a448580050922120c0128363002612a446984c2804b2c2c2a28b6f172e27142bd85dd0986259c4b4828d0a3e34f445982030576328431083210ea2047431b809901de0c0c4da8033017a19cc05780e0800b0d8c00984a9000a234c261400580a21b7c0238bb9146203540358037019a242c1b1801308b209240bd80251616151451f81a1172e17fc2ae80b9004600140be8115125e084c07686391ade02643a883830526012401940518dbe011c5dc8a3101aa01ac01b80cd12160d8c00984591616151451f8b6f03422e5c2ff80b90af6008c0be821310e203b44a18d6f013212042458315043a32841148751023a30142de8238809319cc0e4403789a6135441e836301e608743c38025008e2ee455d812f006e01244858b0b1462092422c84d100a2080c07c80471772134c26a883d01e6087455d8787025e00dc1b184d108b200945858049121601441018005031218e4164829305760ae40e48673006628c433184c1177200dc485838b15e6048a07cc1a101aa124424188b105760b543a8818919420cbc2b58111076a0a6c08640d58dbe3242028c28d177101260238bb909a6135441e80f3043a2aec3c3812f006e07ac1b1845914622c2c16b8c13048208fc5dc802515760aac07c81050592092432f84c100da1a8c14a80210716012402884a1093a035412c4295806619cc30f822b12ce222212cc539053109063d582fe847f0aac07c82c9177219dc11f87ab13c908fe4e5823083d7134c26a883d01e6087455d8594806f0b4401b8594825f134c26a883d06c613e2079c36309a6135441e84f906c6134c26a883d0952130c0798a310132134c26a883d11a6109c32f84c082231e9c1b18b0b09a6135441e8459095215ac5798b9715c207544da8967063a1b9c58f40ed87ea2c8468081eb0f95011e02383c509520d8c26a883d0be9011e1b1806b078a03b41868abb0b8e080c13683c3095228fc58585f5008e20f4496811d08ba1e2c23d8c4314622bcc0d640ed95e6319c22d826d11ea0d8c426865f01da03ac09a87090d421eac0f289d904b219da076c4a906c617d2066c3630afe3602035c3630a9e154461c8af5176201ac07480eb01ba039c42680cd078a2e7c55d821b01da27d450d86a7176223d432f8b0b184e049c3b4879f15d208c43c585970b222a42076c06b01d203341e2821b01ce2aec5cf85511762153c06e8363109a011c57a8c390b8e0814496811d08ba1e2c58581ac819b153c03580470aa203745d88363109a15342a38af51872080c06680ed02220a5411f8363187212a419983d7025e18e42998042847f20f4102892d0f162c2c0d6411184060d8c03580e7008e15342a384a9055e14c455d811106660d841d240ed8aa22ec40358bb90402080c0758c39047e0ea42838501074603b211fc3630a9e30e457a85470a9a15445d8806b019a011c06e8203109a039c41e8abb040a24b43c58b0b035b080c15782c90cbe1eac2d38595135e03ac04840cd9772080406e8203109a03ac64882d705a20a741488b0b035a0a7416a820301d212a41218245048e32844968303107a0ccc21d80cd08f506b63a8809901da0ea441e8251125a047422e878b16ba13143368aab07ea1eac3c040ed8a0e140411e406b987212a41b184c30bea234c5dc806b05a208fc2ca406b840612a41b184c311a62c2c2fa8bb907ba12cc51885dd00d61a8c35480ed09520d8c2fa8b59177103b62a88bb115ea109c32f849901da06b43d58ad117ea1e020d6cb43035a26d20d0c90b0f4e1e02091cbb90d522ec432f86df0f4e0bfc0d0867b127220cc4c382db18923422035c4a906c6130c46985511762109c32f84b3146201ac26040ed85ae242c153406b86c60f4c25484c311a62c2c2fa8bb907b60f74259886b0aa22ec42a68547189a22c415d890b0f4e0b3416a80a1194217642de806b16be03b404c86ab04821e0427e893908a62542076ca310bb5)) (q (ReplayFast.packedGroup 6 0xe4e6a381e305ee22946e5438d8bba039c34b42f79a8e0bda1bcc84500920ec452b437784062eec1ec85e5133a135c26c883d0bba0d9c03f436b977612a42fa83671a3105ae5d8856302d50da64ff899504550d0607380e9068104fe09f823086c3356c5438082867b2e343c742cd9762372c3c4833c83fb386c4af828f1eba3d7c4de8f51143e2f5c79e80f903f908667a4821b05220b32107cbb50406129a106cc071e92344c07140ff81fe2c520b5c20d041e2ea456a822881c73ed414f8215075a038c31982a281c732fc0b540a39f7e3d24403888b1f6a028c378860506920274071821882d705ac0848faf1f66223c3198fd482f705ec0748594840b05e4102435988321c32186c86d0a2a0b147ec839506190d065d48180867316e42f183cd1a1909e613c8748861b0c340844335950e0d3205bcbb50c4e38c470d8d47016e1982195cb150a2a18cc16242b39f6a0a7a0d9cfb3053e06cc159831f8c663f620e4c54300d903b65da80ed039228f413a424395da1eac56e41b38c660a6a02ec3c30dc2066c0b3816317ee17ac5d9883d067206cc220843d0c8e01742a2416b9f6a0a7c29688130212181405183490f7a0272060c1670aa2171c5b382b9024a080c3ae89af0556090c68180e9063e1e1c0b5850f07960dac06088a086431cd416f430585921262153c2b9068103b60768bb483f72eec1ad8304808f052402341dd84ce1de20eccf490bfa07620edceeb042a086c16641d990b20a9a0ebc1db03ae07740ec81fa863b1eac451431b9fc2204a18bcfd90de10c367ea8faf136d0c2e2f7804a854f2f6c15343099ea207c425e41138226292c12d42c591020b12159c28105650b8e1718812854f257c1534301813a0d22171cfd905b73ecc14a42a790da301c1408d1b067e3f6415342cd97b6301c4368d1b058b0a047ec82b386920a9e409809c85470e3443f429f871a3f2214dcb9b10fd0a565cd8fc885273d5c7b542919eaa218a147cf551ed50a36151884885034034443423fa01a206204ed00d0139081e2f4823e839b07345dd409f813e2ee202cc05906d1006600f80188127132404941c7838e2eda043c5e9010d0026103800884eb097414f419b8aaa066a102c4cf0409053e0a78bb684bb0a0c147407980f22ec212dc281183109660de8a1c84932eec00981cc8483004c4c8423f85c212aa0d7c2d7035d08e619d884a84373d2410d421f98d22e6210dc89100423d5210acf4910c621647aa85fd1e6600ca010c021060103fe34380ff06161cfa052c0a508862e3a100c85d172e2b8a0e3c32f038d07fe254847883fb3bb422a41fb8d1a11241bc41f7803e007402541f1825204b464c41ed8282051464c4017802a005c02541519dc6347c3808300809b01342f3414b82a2052c4c341eb809618020f3c5d30b51060e2658182839b12a41b185f48393185c07641bf83ee2eea0d6c1cd1e7906861288984831304b409e88ea81df38c40778bb483070f342da8be682fb24fc1c9414f956e03ca019ceeb006503be43a80ee825f135c4844123930a273a019c2ed006504865d8876f0589045e096813d028a07ea08ac0131cb504464568a64820b26ac5ac8c3681fb00dc035cddf1ab6351c543871d00d503e65da8e310c4e144207ac2750a9103ce1f28a59061103c63138bbc81df38e4076c62719c9038622a8d1e818b3bac17140bd878e18f205cceed0e0102de5438296813f28a42ed404597621544022406b9ab61bbc19a40518aae060a026cf490fa5012e6548bb68093008417e4047850602dc6e6403d8f1234ec35d40379bbe0c5a019c30900433bdc77f4005800a2eea004c0ab07921e72002c3630952002400985f50012004c1b18bb908b200145d8816700d6049420e80330406200c15c82b303261b7c331803707ae0f6c5ac8021176200f4078816b04861d42010c0470012004c1b18bb908b2200c0028bb116b217dc5b98c6900d6080c0b382b9056604940c98045006e0f6c1eb84a90486091431c816b065e008421880c50739011e3a880990e1223344648b42806f004c25484c280670d8c0048013095211c4004801317720d8c22c83d9051900260028bb102ce002415c82aa8017195418d4009800a2ec40b382030aa625ac65a8783006601ac254836301d203ac073878716162dbc00583c50786087c5cf816b04a2045c08d878b008e00243c5829104b6097402285f1084a00da004c2af05920b040a380090bb211fc5e240098012000c42689ff11fa01245b9855f151a268c115404998820bcc4568a90801317c45b98c7d151a27cc4fb89fb199a00242cc8b8b0a35011e08d85c708ba1c5201bcb730eea10ea005c005176232d40b380e701d201ac1b187870a8a2ee4011894316de362458580eb040625ac3c184a9109a27fc01b894317721ab466b81bf150626b462a89ab001500de4018d5d0e2a0ae409282d7032601143318387009630fc4c7804d03fe2d640128047009226ac5558b35006d01265dc840703ce19740fe40479616011c1ee8b43042a2af44c4404793fe011c5d8812101ea1eec5b9814e808f08ac55581e508be2af45a1403784ce053a012cbb9135a0f8a005caab0986002c0098bb68017059c13387850eb62c2c07a87d7176a350461a89ae800b00140248025008e2ee439a8a29139632440758426800b) (ReplayFast.packedGroup 6 0x30c4b38af9069e29cc07380e91436225c0ee8bcb095e07840c486a111fa31b44ba888304410bc63708a1a85cb0f7c5d842e38cbe27d401a86a1074103866a380e1150e183211bc04d05c506f63e3896915b106ae40888fe835317f467c41598bfa216a029c053177100265db800882a70ae40a941098572004c3ea400980122e5c0848d1682a7004c3ea41098482002207dc94b1519037e3198fbf1a363f6442d8b1517b60a8c08440d184a632ba047cbb90076027a017c82d0ed61e9c516400995d6002415c80d102b21f0c06f8009177603440b2802f176a16e419c80e7011e0f3c494824513d1037e5dc893f145200ec5ac809f0fd2009430c80990fde066424a81df037a07d40f282310352196c0a581c3104a2c2a068cbbb15d6002415c8ce101a200245dd802f172603ea068cbb9127e28a401d8b59013e1fa4012861919d602643f782370332265c0ef859f176e07d40f282310cee09440a580d0805f2eec5758009057200bc5dc893f145200ec5ac8ceb013e1fa401280990fde08dc531849503be265c085859f0b460d9c0f28bb702a6196c0a58c2b04a206ac0d481c301a20564585882481a306e449586e1107a0b5c0808927161900be5dd83cd0b7218cc7df8f7115d6351c0a48e1b07963b8c72d852900120ae406985fd01be356c07e8a870e8230c417583771a9a3f8406881590f8605946ef8bb70ef233bc17b84a91dee2c9c2b6839f01da203c0738eeb06f22f9477f8faf176a189c67e802f00962dfc010885b17b638c41b086610c023cfc67c8c07061a2c544088f35127e101417240d180120ae40688a7b17690b96675823681a3351c0a48e1b07963b8c72d852901a600245dd80df01fa1d0461882eb05ca28a479a85ed069e16e41e981b901d20ddc0738be51f5e24ac6a68fe10b4a2a1c6ad85fd079a18cc7df8f710572377c5db831d05ee12a45da884d1b9a0cb4313802b016e3bac0198e3100f6347c42d8be31e7a2f6c1228cf901a2301c4aa830d069a33a2172c00905ca0ae453d8bb485cb2eec00481b901d20ddc0738be51f5e24ac16b86e11a9a3f846a381491c360f2c7718e5b0a52034c06f80fd0e8230c41758a871ab617f41e685b91ee20ae46ef82f701da3bac1768049176a189c67e802f009638c41b086611dee18cc7df8ee31dfe2dfc178885b17b6180479f8cf9180e0c3458a804d10222dcc3098d45001e3cd4172823086ef14bc5da434f86ce21345db40df91de039406f8bb702c2319207eca871ab6351c711811301f90b9649f803b16b20b92196cdcd04ba386c076410982123ecc03c43239452197c61f8322860b2ec432f8aff003628a4384895b06090c8e0d2855b0e56248a182ca29127e2ec457f865f0e120cb435187651add0b9e27284e7107a0c8a048cbb10f562ec457f865f012224ec1d5400980122edc5d8824105ce004c2b6423b8c7208ea004c377176200245dc8d8507fd09ce6a38393069627ac6ef40799f7e18cc2e0404f9b962ec4771876d0c0217bc4238d5880132edc5da852f1776013c27084e3107a0024203404f9dc6351c0a48e1b0796034c6e5899910a2396c61882eb150e013c6ad83d71dd60bb402485fd176209cc010885b176a189c71882970cc22eec25485e5060a0f341bb8faf1f7e18cc1a7804f177612a418283cd16e62ec457f89ff00f2328c30989d5063a19dc59e8b9117160d9c4b3841f14e608ac2048c9a869f0064052821b12aa0d3c205840107c6039c074804b1fc23b8c77b8f710c02301c026830c88173d2431986271fc2396c6e58bb11dc6386c6ef831d066a3dc457c804d1a7e039c074830c881328cc4fb859d1711101e4c285dc88030b44004816c809f2ed45dd80df09e6013c016852e860b2edc5dd8bb5132214bc07380e90c9108ee652823b024e0c121bbcbb1176e0ddc5dd880317690dde5da8b0b06ed0ffe5dc81a7127e28a45ac802503c909ce5da86271c62386c6a38d5b06960a5c69c80f8845f0874055822f04e50fee41e8066840f15f410343f98dbe239c55943ed862a134c38540f99c362dfc07081f703da03e21f1cbb505a2080c46243dd85a205ea143c017050e2f62109c7b102d20e8436086a30d7a1b1c5da84c10426119a1edc4cd0952261441e85f4878b0f1441e81cc84eb372c6a38a8704ea2c9414b8e3086470d8c2fa40f9864603e21ebce1b1b9609d41eb40858bca021204dc09b01a90f5e67287a0876f248c11842c7976e0d8c2548bb50afe33ec14c842d08560164472401d9c362dfc07081f712aa03e200dc96708bd00565148bb115e6197c00e801b002a171c038827905920edc1d04279803a006c00a85c704f201c40938bc081533bdc16389c1015108ce5dd823318550f567a880170979063e0df81cd078a1b8441e818f17aa0b2404c8d1487a728a451886e886171804185833482e3079456c416d8b2a2eec0b68171130a21aa11cc4a9175208e21e8c0051769040e39b883102050f2e069828c8793171c2668b6717910ef65dd836307650ee632f859319020aba1dac09919590ece07284b10be909a635b859881271324049817906c612a446984c304d220f204dc4a901350eae684898687532eec6b988d30aa50e8e4ff8628873b079403f439584ca077203cc7ab11e620bc03c42cd9bbe0b321b0cd4706c10cd66a38d5b0669)))) (q (q (ReplayFast.packedGroup 6 0x17ac52780af187a1114079833b177617ac52780ab015e077425483c30bf201ac0018669014a16843998a250266245406f40f3923e1a9c12c887d0db103be7df81170c66018c33b8b1b02021b84079834f026a197c0774101977612a40468af901e502ce050847c811702cc23d402b822e00aa03dc00f0cee06fc50d82310d6e23f42cc88f111ee28d4204402d898617d4016406f977612a41b181cd098600b662a8074805700ac2af89ff024226c42768267193a2fca015cbb7177602341e18bb5005a00ac29f85350a822bac5ad81bf0032073425486e101ce029423d848703c223ac33b82530d4e23f42c6813513ea0b2403d8663055e1e6c41e808b05aa01bc0f9822c805b2d6c5d882f111ea25b435086db1a8500ae5db802b0abe27fc080802d00f904060158bbb0abe02345758b5b020207943b38d21116a25d433b81350dc212a457c41018056157c4ff807d8242228c3dd84ec80d734142a9816905c900b65758973038100ae5db8fe103ba2eec5da8d05150e356c004808d07862bac7d78d4709520064080808d17762ed4254806b17220f0c2f5833b1442293c22280af015600ac1b3834f14e6029401686a70e6a23f436c813510f625d4110402d95d62d6c475402b83ba2eec046833b0bd6293c05580af078628842228aeb0bf22d6c0878a2500c22134370802b005a01f406f81ef0d4e1cd436c887d05bd043e0ee8bbb011a111425483c316b602945bd86a70e6a1b6443e88fd163a29cc01682b9055504067df863303c219dc58d80f306ce0d3c53981350cbe03be6e6834b01dd03ce0468bbb00322bac0f081dd163618cc7df8a871ab63f847d78d47063a37341a580ef9cb63b8c0a4825b054a0a34294825d0e8230c41758f711c6203bc77582ed0092076c68f860d0736377a06fc96b067617ac52780af0786288422284410952341400187370cd216843998101120a09bc0e582af04fe0b04087825f178e16742cd8260814b2eec50d80a5034229ca052c65b143600d4360406b801202345dd83c31fc23dc45ad8faf1cb63b8c6a38149183607741b3896912ce0d3c5db8ef7193a12a46158b47168629cc6ad8c69150e286c5da8019014a255412d82a5051a14a406f8f350736377c03582f70e8230c4175880f0bda04bc507863303b203bc079412f92ce2bac63988b719e61d9c0a086a712ea31b206fc7fb0ece2aaa046cb5b177201d43568a290ff626b43b381e50017002c6164009811a2e5c004808d176a037c5dd8117166605740c189ff16161dfc5468189025e2eda0aec15d001106262af894b0ebd037e04680df0012062456982e48313037c004815d17762ed40c480e901ce0c3a0c4cce701bd048604a82670311037e00480df011a157c59d89ff024202540c4c62b0455048659d8acf17be099a06fc009024202345da8b33167a2cec00480df176e2eec1ec85e5095204bc5dc83570d5a28a449c8933128619dc15b81890f8605940b08b0b02a21c3c6368a730c0e0d7c610418986ae2ee44998a2905160b641a38c3f1616062206fc0df176d0626133815192ea260c56d412f977612a41ec85e5113204bc41e89450bba261410e80ab07e20eba06fcaeb001202345dd8b3d167612a406f87c3161618ac67781510d7e0b9c3708347095d05464e38b0b11462c9c35f836715f212fc5dc893f0049037e72d8ee31a8e05245da808d177634146ad8a870012057400c85e507b202944aa825b054a0a3429485fd1f5e3d247b88b910bf23f8459e8b3b164e037c1cd8bb481bf377c03582f70e8230c41758e3101de3bac1768049037223d43b18dcd0dc218340a88d1f12be301c19080df1ea23cf479a8a29031106e6575815d0372373432f8d5f0ede1eac4b08677138620cc41786a7091e1c1c4618a4883733dc47d78f490bfa2eec00c85e507b202944aa8aeb150e356c72d8d470c1a054468f895f180e0c8406f80631ea219dc79e8f350d5a28a458e81b88313286c0c44321972614ba178cbb1134224d419642e7869e0bc42b642d997720d5c3568a2912720eda145c6e103710966353832083df22dc118893b03dd079e24382c106e106263568b6916622b1443c8a13186505765dc86ad011d02360468bb6817b351c71180fd1052011a046c08d00120802046c08d176205741318008811b2eec12c80bd02ba00245af803b176a28a4356826305ce1544268816706c60b64488896b051602340c483eb03cd0b9e2af839484b302f40ae80090076157c49f8aeb0382096205ec00902ba02f45da42b7867612941f081810a5605f607485dc817b00ec58785e514521ab42ed8c15078e1114685833302fa02f45758bbb113220f42b6868282fb00ec5878a290d5a176c1e38c15088a17945c780af1a96045c49f8a290d5a2bac4ca82211a4207843608c6d0cee195443987e502f909665148b69127e2bac4928a2304b10a2e0b3855100460b620aec15d177506260b3828b06c60f3423f818905ce2f1432384630685062623f8473090e028415b8bc482bb2ed40c4800902ba2ee40ee816712d612a4173c363079a11fc173816705160d8c1e681e70c8e24445e2848706870b042d841e78b5a079a19cc6e10dbe2562171cbb105c60b92196cbb107420b920eec343176104865d888f502421eaa0c4cbbb09522ee41e3800915d62ed42f28b5b0d06) (q (ReplayFast.packedGroup 6 0x584677836700c100c65ac893f15561a8c03e80248023396c7718d470292002c70d83cb0a52034c07e874118620bac5438d5b1fc23d2400486331ee20ae45da86270736377c17b80ed1dd60bb402482151c6200b41b0821b0042198460383ad01163b8c6a38d5b150e002c70d80fd17762ed41cd8e5b1bbe0bdc0768eeb0292034c3a08c3105da00243138e31005a086c1e5852905d6012410a8f71180e0eb41b0866115d63f842548f490c660cec2f5803102ca1f0c0b08cef0606212c77b8367069e342c538801110d60a74345804b0c02013407182a305020d2404e88131fb20a7c7d98faf014a22541888bb91e661a3c4aa8b59127e0834001839700a618bc6e6876b022100c677b800b176a189c72d8bbb0736386c71883610cc23b8c6a38d5b150e03f46ef82f701da3bac0a480d30e8230c4176802d04360f2c29482eb00923f847a48f71057202345dd800b05720aa407380e90dc20abc16b833b1dc6351c6ad8a871c3603f45da839b1cb6377c17b80ed1dd60524069874118620bb400486271c6200b410d83cb0a520bac02482151ee2301c1d68aeb09522d6449f8ceb010600c444a8bf117d60c0c2858403047900c649f8b5914520d843308b0b1bbe2bac7f086331dc63ebc0cc8323053629e401888ad1b9a0a041298349061608dc04e408d97723cd466e86650bfa16cc0f5820c81173efc10c806f1f5e337402681251dee18040fb801703e214146818284810724fc5758b5919d628a45dd82b90552039c07486e10bd627fc18e88a3185a1eec3318aab0326020c44a8bf10a122faa041ca291776018c01481df0dfa01f666a8c3c80f71a8c04f406f8a2a0b12035c6010bde25f46ac4061977612a431840359616116c1ce402d9a8e347c3308a870105002e005808a805726c404a400d8f7618aa005cbbb001a2edc2548bb5001601bc0df83630dc203a40738a1b0f0e077458585510f06059c4b589110a8a27fc2bd80ef078a0f0c23f81e7028e34b45e28d0b0f1616ec2ec82f3171e2a4412581ba80172eec5da806b150e356c5db84a91dee002400686331ee2351c7f0800b14520d3c4268bb906be0f0c00c806101ce07740f3852b179225ac7df831d1b9a09747a48bb90bfa3cd472d8ee31a8e052414182a5051a14a43a08c3105d617b442c8e311c72074c77580331dfe257c60383ad058a145466e8b7f1e160eec1df81ed071e0e4458d8d0b01c2110423e82cf1bbd002e7f08bbb176a01ac5438d5b176e12a477b8f4900122d6c00686331ee2396c7718d4702920b8c4ff800b06ce259c0168c9d0dc203a40738a1b016617f41e18019006a02941cf81e51f7e1a844fa8dcd1c620a0c12e835104ae38e461881d305d6203c77583791dfe085406f8f350066257c60383ad058a145466e8b7f03da25bc58d82bf01c229ec6ef400b97762ed44ff82e300f6217c4308c9d001600ac00081c880f72eec5da806b13fe0b8c7f08a871ab63bdc5db8f49001a18cc7b88e5b00123b8c6a3814900f61b8407480e7143601f42fe803500561a844fa8dcd05060974152828d0e8214a461882eb101e02947df8e311c72074c77583791dfe0854046839b05c502366ef80ab011901ee5dd8bb513fe0b8c5db84a9005a0d7c0e4807a81df2ee403a89ab0165037e55583f30d92087c5a240b395d612a45ad8bb900ea1ab449f8c55155626b410b82510ece1d7c41e8a65066607d468586cb046102ae575893f15561ae456288ad0dae05d2052c4cd030100d63dd862a80572eec0048bb500d601f41e185fd0dc2286c07380e913fe0b8c7f08a871ab62edc2548ef71e9200343198f711cb63b8c6a381490456000448b8035107a06045e48dcd0cc63efc141825d1616228c152828d0e8214a461882eb101e38c471c81d31dd60de477f82150056046c53d8157101a0b2427882590f322e8c63483808057377c04689ff04561ab41b4810505e600aa046cf350066257c60383ad058a145466e808d12fa038203ecc1b172227fc57585f9177201d43568131135626b410b875f04ce2ddc56d8b050ef901ee5dc807513562aac4d682670c55002e5ad8bb90d5a002c5dc402b888a342a006cbb5177601ac006820b0056045c5b98bb700fa0734370807a8117157c4ff812113620294276407d8abe27fc03e402b976e07745dd8bb5001a157c105802b16b602cc0b38aeb13fe037c04580aa81bf02cc00681cd041502ae07483e7107a00040558a06816700342af89ff00f902ae0e2822a80fb01f44b381e5014b099c315408d96fe0d14070400d801a2eda045c25115d2049c51b400d801202342fe8bbb07862bac7a48bb500d62a1c6ad802b1ee22d6c7d78e5b1dc6351c0a484a90032022c1b181bf08f629cc23f82e31436121c0b3896b001a059c1b184a90bd615dc51f8c3d0a961104059400d9f7e045c3198063123e19dc12986a704b225545ea82c9001a373453e82a504ba377c1468741028614a46188e311dd60bac30682ed009233dc42c821b17b6301c4368d1b1fb208fc1a4809d0de201e47d98cdd11061fea045c009011a2eec5da801915d601ac5438d5b16b63ebc6a38fe103ba03bc0ee8bbb095202341e18bb5005617ac19d8a4f015602940b28161179226140458bea814b07745758b5b00c6045c33b80a50dc20ae415440a5811a2eec5da8b5b0676) (ReplayFast.packedGroup 6 0x301c1d68367176e3f845da8f711776197c25483c30bfa0cec2f5836b069e0e7c539847f162a03a4073848703663ebc2e383db112a04e408e820f08ba32940e5827b00b21d3c1d2402d9a8e0a0c7118e3919ca0524069899918623b8c77582ed079614a417580490042056477b8d5b066a2a1c79f81a9180e0eb401585fd065500ae7718d471022207479a824d19310046004800b0002005400d8ee3176a189c72d8e1b1a8e372c1418e231c6238e46728eeb1dee3bfc5db8fe10292034c4cc8c3105da0f2c29482eb00923dc45dd8bb107860f8c00886e101ca03a40738d5b06962a1c14b80f90cc200840ac8633005618cc1f18bb505a23bdc5db8fe11ee22bfc77187f90096180479f81a9180e0eb40168faf05360a041a4809d10263f6414a8fb303563cd45ac893f0646069a015cfbf008a002c0158bbb0dc20f8c000801b07862edc2548bb517622bfc32f8a2916b224fc0d3830504260c8c4c78367073e0b2413c83c1080a34543f581b4808b3cd479e81a9180e0eb418681ab0c023564309402d977604dc1ed401b97622bfc32f8bb907fe28a44d38b59127e288c3b287b106f6070c16e4015976e2ed45dd8001176212a400e801501ca2be418e4015801600045dd8bb5176e00742fe84a91e923b8c3138e5b1c36351c6e582831c4638c471c8ce51dd63bdc77f8fe10292034c4cc8c3105da0f2c29482eb00923dc45d88aff0cbe356c1a58a87052e03e4330821b180e00b4771800b176a189c72d8e1b1a8e00046e582831c4638c471c8ce51dd60524069899918620bb477b8eff17620d2c07c821b079614a41758049042a3dc460383ad00422a1c6ad82970cc22eec5db8009003a00647a48fe115fe197c1f18633002a2ed41688bb70952161419d869100860d9c18e40159f7e08640378faf009a3374300801b002a012a016cddf0f121eac3cb804f009a038c10683971e6a326451481a719221b8457c401d89522ec457f865f17720ffc5148b59127e069c12887650f620d9c1bd82dd03861fa40298c5508b21fac685401797722d643a54011977612a42fa854306be019a000cbb71a8e002c15c801102ce2eec5898d5b150e386c05e8bb50736396c6ef839301da0524069874118623b8c77582ed079614a417580490012000415382af05ae1b846a2802d17723cd4019815912d60b540cd80170c4e2dcc3198f7115d600745dd819b05aa039c074836302ce0ae43c18bf702c628fc1f382290a9611fc50380a11942250c5d085d70b7e2f8c1fb805c803b3efc00786130cee08c477b82531dfe00747188f3d06c206a43308c070c020eb40d5886d0a2a3f6411f8349013a1bc403c8fb31f5e0494060818f008901760dd819c805b28a44d38b59182224fc6a7893f16b2269c5b98aeb005627fc0cc8a650c2a1e0c4eb89e71711005e0fb801717b20a1c2df8be313d2047c5b1401197762ed46828d471ab62a1c0058e1b176a0e6c0238e231cb6377c17b80ed0292034c4cc8c311dc63bac17683cb0a520bac02486271fc2000400486331ee20ae47188361005a1984010801117723cd433281591e7a06a460383ad01063b8c6a38d5b150e002c70d8bbb176a0e6c0238e231cb6377c17b80ed1dd60524069899918620bb400486271c6200b4010801117723cd479e81a9079614a4175804902b23dc460383ad057219947f0808b07923ebc77b805d00f9022e7718d471ab62a1c0058e1b17762ed41cd80471c46396c6ef82f701da3bac0a480d3133230c417680090c4e38c4016802100222ee479a8f3d03520f2c29482eb009205647b88c07075a0ae43328fe10c660aa407480e7014a3ebc14d8281069202744098fd9052a3ecc0d58ef700b9020e7df861300de35640d58ef70c0101f60d581b280bb0d843308bbb1dc618042d9804a8023002c5dd8bb5073627fc5858aeb001200045b982b91452269c5ce8b59182224fc5118cab172233ac008805d07360ae403e83c9127e2d644d38a29055e0aa416b86e101d2039c6a280a51a9e066203ecb59127e269c5118a2913fe2c2c0158aeb0c7e186401286150746099c0888a650f0a04b43348a990c4a209202ec00f0c2608c432d8925131e2b3c4ae899f120a1c7c4a883b513ad004649f8b59134e28a40158aeb033212546938d4f0c2a3552000ce5b1a8e05240058e1b01a62eec00880bd0e8230c415c81671626356c5438bb50736377c17b80ed1dc63bac17683cb0a520bac0248215055e0b544b5862705ae0a9c07380e906c63d2400486331ee200047df8e3106c2198468f821b180e0eb4436807d001618cc0048bbb00220a9c15c8167055e0b5c5898bb5073625ac16a80011f7e3b8c6a38d5b150e386c05e8e5b1bbe0bdc0768eeb0292034c3a08c3105da189c71883610cc2347c10d83cb0a520bac02482151ee2301c1d6886d15d61b845ac893f19d6017477b803080fb2ee466e819b078611fc28a8fd9047e0d2404e86f100f23ecc7d781250aa21e1c488833080bb039c074836302ce0ae42a887870a8a008c285823d08ba0914123883480632d647df8a871ab618cc7b88ee31a8e3ebc24a80631a3600a47ec87e1047e37341a4809d0de201e47d9804d0eda0344185400193fe03a40df836309520cec2f58adf02c62fbc086805d00022ee4018822a80232bac0088bbb01ca0ae45898c9f02ca))) (q (q (ReplayFast.packedGroup 6 0x415c856300822ed472d8bb717763dc40248fbf01c622947a48ddf1a8e37340068bb50c4e052470d80d3010238c402389311ace0f2c1ba8ce503f200045db83b11ab62a1c05b808301960f944de8a5500d2255405184bd1ea20a3c603886700d62d544038ef700b1038e1c68bba80f73d246ef8d471b9a078c5d8800d176a189c0a48e1b01a6020471880471262359c1e583751cb633940fc8001176e0ec45858faf00f62b3c5dd8f7118ce2ee479988a5009a356c03480b717b6038c03d8bb70002319c5d88ab917720ae40398b59146200ec5c88b8b12f624fc5988971132e2bdc3f48389071633ac54d810b05f60642071cb5917222e2c49f89791dee009413581fd0d7e12f460387851ea2031c07f85d480f700045db8c6717721de43dd87c1155601ec0f240e195d605c2029c053177101ce5dd83d900e50036000800d18ce2eda06fcb0b0485034639a826880d714544408079067e0274319808c80bf017c658806a818f3ebc31980c68183145444086330181032e319808307ca01a44af8c07075a21b403c833f013a023428a8b151ea212f477b826a80eb1dbc07b400d9772003403a89ff1555031e14d82db018301e40468300817b2e445b88b4880e701cc5dd40bb8d9e312c17f407386a601ca059c0010dc22eec1ec872109522eda055c0871fa901f65d889c3066e08c203bc07700fa0d22054cb8b0ae5028e13889dd1dda0bd2050cfdb047d02567ed86f081233f6411f408d9fb20c6a045cfb51f85021e7d9888e81073bb4176407d9fc211aa03ccfe1050101de7f0881480df2114148406b85fa0a42034c5ed0521019e422885a80bf0bf442d405d84ba1d0202cc76d176d015e09f8bb8805f136c017405182ce0142029c93706e5013e3118015064d00ae09b8203175220f4015402d91ea00b2026cef7029d002e4d38b5914022bb4514893f1b0a197c4cb8017001600a401281e51326280c47982ee80970d4c2ab82a717ee2902010cbb111ea0082024c56302d62b545f88238808b20bc419835c8087044c023403186a60d045d482ab179205940b080e700c100be1aa87b2805b20c432c89608057065c2f5813b05a208bc03340218f6e2caa00dc1b7115500065da8203000100667a485fd12bd00266a38d5b150e0a5a000c00900022e5c68b401597621d94230400f977603942fa4009800208040078bb517622eec6458bb7176a003c5d88bbb000200241b181bf003200846ef80150492000200acbb916b2005408a800508b217dc5b8801b127e2d64000833d0dbe23246b18cdb19e5006e5cb8b42802b3bdc7df80151a8e003c6e6828302920d4470d8e23064a2ed43138e311c72356c5438297164a3b8c77582ed054a0a3442882eb0092085400086df17623dc400486610152006c10d804d180e14541d6888115d60014018402182a62ed200cc001172e2eec1b184a90002003c5d88015176a06fc0108019177224fc5ac802515be00044858aeb13fe01dc5858967020d006e6ad8d47150e0a5c3308ee30035006619d85770bd62eec25483630786006461e847b07e20fbc4f480430c7100860848bb4803b15ec0434015800200245cb801504922eda00acbb91452269c00b893f16b2009400a401b80d60cd200acaeb02ee2ff443789e303ca01a41d3401196e62d644d385f6801f2edc5dd80010dbe239c0178aff0cbe004c1b18249037e13fc6b181e908b2005a005cbb9134e2d641ac4001976e006c5dd8011039a1b842fe81bf1dc6002c5da86271cb6386c6a380011b960a0c7118e311c723394775814901a6266461882ed04e62ec477b8eff01f2008400e87891bbe0ef419a8f3f03520f2c29482eb009205647b88c07075a2a1c6ad801515fe197c00487ab0f2e00ac58a863316e601141518f35001e3dc42fe8b15176e2eec0e686e109520ef45438d5b06c63bdc5da86271c62351c2bb833b15be010c0168bbb040a0f12016cfaf1f660a7c18f823f069202743788fd5111e222c37b81f703da202c348400f9f7e02440078515059219dc7ec8bd5047e02641a4809d0de201e47d9802d1f5d006e00a8001003500760088bb5177629f415e89590dc205cc320800117620b445db857f002a0d8c0df84a9040e0f8c1dc82c70e7a015c00d83c3084a032c23f822d065e07540da8ca1178a031c2ec85bf08d900560058e5b1dc62ed43138e1b1a8e00046e582831c4638c471c8ce51dd62eec008827317623bdc77f80f9176e0d8c0a480d3133230c417683cb0a520bac0248f7115fe197c10a821b037e0ea42548c071ab60eb454382970cc200540088bb517762edc25481bf06c600045d8817312b215fc19c82d107c6039c1dc873d003a0064065822d00ae02ec14c83fb00be127a00acddf009e013431982a3009607341e185fd0dc211ec00a8fbf0a2a3f6405180451e69012e00e8bb6808b2eec008836309520f0c23d840500022ec400581a7127e2d640e686e115fe0c1419182c9005b34541e24015976e006425483630aee17ac19d8c3d00860fa41f8823a80233bdc5db8fe100162ed43138e5b1c36351c0008dcb0506388c7188e3919ca0524069899918623b8c77582ed079614a417580491ee22eec5d88aff0cbe002400a801b0022377c16687890f561e5c054802102b20c7458583670766356c19a802d150e3cfc7df81a90056) (ReplayFast.packedGroup 6 0x29da006cf331e92356c01280171b96396c5dc8e31176a189c3c48d471bbe2a1c02088071dee052402182a500ba30c40a1814f00022edc1d880471ea20a3c101815f06ea036c55b806f0c663dc460383ad16aa00ac44580a90f562c2c0068f5d1ebe02ec5c88a19143e06c439f878104ee06bc2ea400d9e923bdc7998a871ab6351c0a48043054a005c6e5805d1cb630c401287891bbe050c0a78001176e0ec47188bb50c4e011c7a8828f02be0dd406d8ab700de3dc460383ad177200543198aed0f562c2c27780bb001a1eac5768bb90ae62d643b786ad036e006c0108075005a0b0c05e8c9d105e20cc3be8052801b386c02c880716aa00ac44580490c5e2f3c00640418f12377c5438ef71a8e01641318e1a802f01045db800118ce005c5dc8b5917762edc012801312161e9c000800906aa2c2c04d878107a2055200bc001176e319c5da805117722d640128155004a2ee4004816705722ed410182ab0dc2005c5148c9080832ed40048bb702a60e6a012c001176e319c5da8051176200045db8bb916b22eec25480090aae0d5415c8167109a274c49f8127004a064c020838706fe0e2c01183a508f60bcc181825106d101460048005176d00ae151800917762edc00a80010566024401583491f7e027404983171f5e02aa027c009000a2ed2023cdcb1bbe2a1c6ad8d47097a028c0ee8e1a80630f7444e800907da0002015c881011602841a4809d012a18cc7ea402781122edc02a8d6c802f002458580170f020b5c290401796b21f3c3e687d1156629fa00ac015001209045db4015977600240008015176e01cc4c880e701d219241c480cc802b2eec0048bb713221b8400080731462319c00b8bb916b208445da87ab1616324400480010bca200c0aa81a5138600540018ab30baa0b5c164878b055e2ffc29e8288802f00045dd800917622edc633807313222ee407380e90c920144011838300122ec4000805102ce155c49582110572068c0c980a7023216bc2e88724802b2c2c64887ab0f010026004800118ce2eda006c9710205002e32c8102801300245dd8bb700020d4c119803080132ee4514893f16b200940138bb1001a2ed40138bb9145224fc5ac8025176200045db8009134e005c04f809916e6011c5c8803105a22eec05489e7043a05b4370800b0056181c1b4400d972e1ed402740099e6600040068bb9002a2d640138bb1176e0ec47188e1b1b9600245da86271cb619846ad82751dee09ac25e8d470292034c0408a87008624c46b3814f07960dd40fc808300be2eec7b880311e920f8c7a88293180e0eb40318b151eba3d7c4de81b117021dac1bd4047804e2ec406f402780622ed41cd812b176d00560238bb9002a011c5cb8026802b2ec400a87b511ce197c30d8b9701c1009e0238bb91452009c3da88e71336197c0e880d507f2164c113861b03ca2c2445687390e761d9403540278002011c5db803117722eec575806900ee00c45da82e1000205fc5db8353177212a41ec81d70076009c039407780ce2c2c1cc8ac90d46023a035c31906f501a657581bd04ca20ea013c389070a0df41c5824f004e0652023cbb500620b446948bb1177600045db8353176a00c41688bb91452177402381c70dc22d643088c9100060692033cbb706a62ed4104808480c700c45da8001018e03040158fbe8063062c01840499e662ee46a38d5b150e0a82018c001176e00c40248c6711461f043dd8bb907fa18a4351809e80932c2c01885ab17620ae45db800111461f0c3dd87c118ce2ee40248a29127e17cc092819306de0e1c1bf8aab16b200945dd80d9074e12a451340498062228c3e087bb0f862bac58585ab17620ae45da820300022ee4514893f155612540cc8b59004a0abc3f48127115a0e9c16b8bcd108619a40a6403180622c2c12187ab176e00046338bb916b225dc4bc80250d7e107c3b2878516720dec3f48a9d13861752023cbbb02fa038a018c049001a2ec415c8367176e2ed40008bbb008e158c092804116e600c42e38235090a21dc04c897b12ce25e40528613194619dc636870f04a20f9c662403197620124023800105722ed45dd8bb9134e2dcc5ac8bb7006225dc4bc8017004a279c30383a2808f00045db8c6700d22ee455c8049000201ac5dc8bb100d22ae415c8bb7000202cc0398b271462018c0238bcf030e24fc4b883891662265c61f8ceb115a19dc0c8866919c5011e5dd8069001a2ae45db8bb5164e018c000807314623ebc7b883b10c4e351c0a48e1b01a6020471880471262359c72d8ce51bbe37345d888a51ab602dc04183cb06ea07e4799804d00922ee43a3806717b62a1c31980b9035a33e4603829b134e1a6c657833510222c5416d808d00ee3f540438ef7054101ae60889a716b227fc132893f12f2108a034c001176e319c5d8804917722e745858bb7000202cc0398b5914621dcc5758265127e265c61d83890f86018c67586770d461632024cddf1a8e37340f1800d17620ae41b38bb50c4e052470d80d3010238c402389311ace0f2c1ba8e5b19ca07e40008bb707622c2c7a4807b0ac60494020806b159e2eec7b88c6701c601245dc8f33114a2d645c88b8b1f7e01346ad8069016e24fc4bc8ef7004a07f413586bf180e12f43c288671ea2175407f80c080d700045db8c6700f60d9c7998bb1024a)) (q (ReplayFast.packedGroup 6 0xe5da80011776037410182bb000a002449f8b5915d600c425480d7120e1c8c0018b97005e0ab402482d71762002c515869f006a1fa40038496801700045dd80dd003a003a001c001177612a4391800515d62d6449f80030186349c27c8755006a06140f24009976a2eec0008009176a2eec2b280008013005c10180dd152d00165da8005001d000e0018176800300240008c67176d00265dd8003001a2ee45da801100022edc0048355134e00945ac820300262ec40058aed0036170c19c802880172ee40098bb1001a269c012801913860054096800b00062ec40068bb91822269c000893f013e011457f897116fa1e9416e864d0c2900565d8800d1772269c0128015046100660068bb9134e009400c401380062ed40068bb9002200045db800906aa269c0128b5904060a9c0258d051616004c0758d2f05ae35143f98057083219cc2548a3112a211ec4a180230841000e0018bba803304a409e80331771005e02080170032000c5dd4019972e013c01f4017972e005c5dd804100062d640214017972e3594585400f803e2ed400b8203001d005e15d8008801f062c5da80091cb600ac70d805900b600bc5c58b9100a200e4067829d05ae356c0168037010202d40298c3103f2003c5db805b001200e4017829d14a1003e771802b1c3600dc0298b0b1dee27044518367008200245db8d6912d2259c062893f15d63dc45dd8b59176a189c71880d709f2008401d804914561a7c3aa8f3317620064023804d129a198420c805f002e003c64c82c3007a180460388270c2a31641d68055004d016e02c8b0b0ee500e60048039055901265dd816502c20c0c024405980121eac3e18bb1044a2eea02aca891551014e5da8e3101e101460048ba7177501065dc8041176d013e57581bd11aa188c28f402180120d9c0104035891a00d2024c123177501160288bb880830104004402d8056386c06982b1017e377a015c02b0059003e4188a3116b2003c3a6404390e226b45a140118022003201ec4bd1dee270201dc03d095212cc22c849b033d00c65db8031134e00346b4836700762c2c03f403b934e00345dd80dd1ad20d9401d835f12fe2ec403680d7176900ee4d3800d17762edc0c68d688063269c62a800d13a22eda017cb97128100965dc8b591401008601e8bb6801f003c022401f80062eea007cbb9127a1b5407a400795860082001c00715d6000c06e8211120e15b4677400780060f644e88bb6800700bc5d887ab0012001c5dc815b00860004004800d000e2ee45db804f001e000c0178bb116e600940a28aed00f9000e02180010012001c5dc803b005e2ec40168bb7009e00341088b73090a16e41e6835b00061cdc018800b10d2351464d80af05ae2ed43a9817b039e192400f87a5159a202407d401f88a20b24157817915761044189832900e2007c032403b8dc207ea017c04300020024006800717722edc027800f04222dcc009802f16160b5c6978025006235143708ce6801f034437081fa800f01245db8211001a0024000804316e60164370805b001e016407386e1001a001c01d8b5904220024000804300a63514559805505ae245448282c911f2250c1578abb06260c544a880971705015602c80e90012039c370800d000e2edc10880431a8a2acc16b82c9055e05e4064405380b600345b9804900aa01740a28024801f2ec4009802f05ae014c007405d802a08c202dc043176e0164370803b16b200343548a0501a2013c31d4059976e2644004405595da1ef453b4053802a184c0178bb080a31b6c351800d135224fc5148921124618b2027c2e9000101260048bb505a200045db857f00cd010e02184f50001010e02183d901ca0844483816f1145011e418814b0825010e0218363176d010e25683d90e4d01065dd80dd008230a439140419776037401ec1ff1775009e28a888100f2009c1a44035946212245dc893f03bd00ce5148056805b2edc016820b001900c600686df121d00b66338000804b149400640199bbe009200bc01913823d2400b402b977600b41ec802b176e2eec58582f9139d00ae5dd802d176e0374111802d17760f6462f802b01ba241c3f388a2805b2ed45db8bbb01ba00c4016818d08b100b6018802d17722e5c0584031977600ac3018161137603745db806101ae2612016cbb7005a2eea015cbbb176e2ed40168bb9161612a45d887ab01ba2d7c0158bb717762ec40168bb9000a016a015c0350ef201fc4d686a517162e441b3863b09260fd4668804502a200aa016c4a901ba1c8a015cbb115e60b2a013c09d0c66023200ec36304f9005e00b812d003900965d88dcb007900864188822803b3d247998bb912be0a3c1ea8504802f3ccc01989c11e662ee44af828f061218ba00ac7ab161602ea009c2b902ce0db438a400f994627e2006cbb7002600340048001096e0d540074013801a2ed40568bbb177200545ac8bb7096e0004004835504aa35cc07282d3060e1204469801d040616543c687a90bee0ad46278c0518d20754013400d976e00046338bb7009e00345db802500122ee400983f900020d545dd809b15da29da006c00d176e319c000400d80122edc0068bb900020d545da80171776006e004860902e600c200bcbbb176a080c1f18009176e15fc00083550d6600940e3822d0b860ce457682531566) (ReplayFast.packedGroup 0 0x5db80011776000c020826d1771))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400600000408000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400600000408000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400600000408000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 175, 182, 205, 206, 218, 226, 229, 231, 235, 243] 0x808a40400600000408000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
