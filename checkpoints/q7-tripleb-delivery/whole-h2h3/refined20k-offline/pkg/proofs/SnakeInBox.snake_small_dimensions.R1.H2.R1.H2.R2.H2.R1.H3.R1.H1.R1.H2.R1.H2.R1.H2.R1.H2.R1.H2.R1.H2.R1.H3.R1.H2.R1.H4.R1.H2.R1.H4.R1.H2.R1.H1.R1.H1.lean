import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14f8ee)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15687c)) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b8d3)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2c45782f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17e27c4781f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11d80a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629c51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438841) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x720dc1a833)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1b1) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x103175) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x15a29416825)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1548f8)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xda1341680d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e470881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2744a88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x150870)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5a034)) (.fork (leaf 0x1822e45b839) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1822844e899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3646b897)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021f43a86d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1538f6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c234467891)) (.fork (leaf 0x18622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1622a453889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b9)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc31833) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1558fa)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4780f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc5783f) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x102a03) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c678af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17aeee2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x13e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x106a0b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1518f2)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b5)) (leaf 0x1d232462889)) (.fork (leaf 0xf61d439833) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844e821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722dc4b837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d44e83d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x181efc2a8)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c456831) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x73066)) (.fork (leaf 0x1722dc54839) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1b232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x14227c1081f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10815f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467851)) (.fork (leaf 0x18624c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xde19c27847)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e75cc)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d22a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422644a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bd)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61dc39833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a625449883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043c871) (leaf 0x121812))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1857032aa)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d452825) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744a815) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0x123896))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c457831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744681d) (leaf 0x106605262))) (.fork (.fork (leaf 0x102169) (leaf 0x20238440861)) (.fork (leaf 0x2023045f8b1) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622b454831) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d439835) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1de2c45788f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a6ed2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4781f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c6388f)) (.fork (leaf 0x104177) (leaf 0x11d88a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1722844c889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16626c49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x151872)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b3)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227448821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1816fb2a8)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23bc678af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2544681d) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1508f0)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea394718c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c22844e899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17def42a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x10616d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10615f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467851)) (.fork (leaf 0x14624c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xba15426845)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bb)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61d439833) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043f871) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x184f022aa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233448851)) (.fork (leaf 0x19226444809) (leaf 0x123816))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc48831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x17a2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5702e)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x1ce35c63847)) (.fork (leaf 0xde19c2782f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c48821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x104a07) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x153876)) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c177) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x14622c41803) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x15a2744888d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15229c52889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b7)) (leaf 0x1b234464889)) (.fork (leaf 0xea1cc31853) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2e45b837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15587a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722d452895) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023c460881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xba16c2a853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1d232463889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be35c698c7)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120810))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2fc5788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d45689d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x154878)) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a839) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17627c4e89b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2340e80d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18628c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x152874)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622a452889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1722644a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bf)) (leaf 0x19e334658c3)) (.fork (leaf 0xee1cc31853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x16629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53897) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438861) (leaf 0x121892))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10d18f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45d89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439835) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10a169) (leaf 0xde1ac33863)) (.fork (leaf 0x2023045e8b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e3a219c51b11be2252217c38906de10b61988333057110ae34689ff0cc910a65c386e1186a1b6a213c49b093a1dca20fc11d023e0af220dc485090e1cfa20ac329064a0ae2207c2d506c91036197832d0571102e1898319057910068289060867f0cfc74743ff867e3a321fec33f1d150fee19f8e8887d30cfc74342f585ea369a1ecc2f51b490f5617a8da287a70bd46d043d185ea367a17cc2f91b310f3e17c8d9687930be46ca43b785f2364a1dac2f91b210bf617e8d7a87670bf46bc43b185fa35da1d3c2fd1ae90e8617e8d72872f002c6b54395864234521c7c3211a250e2e1908d10870f0c84687437f860633ca185c30b19c50df61858ce0861b0c3466a4337861a334a17dccc5066e0bec65b436b866e32ca14ccb7b0531052e5bd814a814b2dfc05240a396fe028a1b4cb8d162e0d9e4218a3086cb0e041b74363970e1b8460b86de86c31a1c36f4067904e290c510406180ce018403286250fea2e1a1a1c827148621721a0c11317050cfe74180011d090cf647b88f917350cee0d58b8682cb2dfc0b181648647021c03e431d9402280c15d4307970a1adc60686b4860b33ac67680978afa2e2404b8b8a85fb35bc1628d7085f336346c781638d262e1c0b1869517190bde6be8bd11afd0bd66cd82cf1b3903fe6ad8d59179634ba07acd4301ea3512005c00b1aaa350c6a282f300160c7c1908d5501fe341468a8d2700160c841818d5501fe355c69d8d3d1a5e348c689833b1a050bce68c8bc91a3503fe6a28d4319f62efc67e400b867a03fc1908d17063e342418e8cf9061633a417b82f505f20bf418282f30016417c82e8c788017002c64342f385e63252182c305193d0bf617e8cac85f30be465e42f585ea333217bc30719b503fe190831f06060c2c1868d2b1a5a346468d8d151a0a341c67d8cfd19ea338c66a80ff05f60bdc65a8cb7196232940b78ca281ff331465f8cc101fe0c8a19ec321063e0c0c69f8d411a5e0ce46938d151a0e0cee6798ceb177233b219ccd2f1a322f1468d4337866e32841608ca2866f0bdc65243238c322e0a190cd0b058e343218fc303063a33da181c31f06420c0c17d82f7198e33246608cb5196e32c4652816d19450c861868cd6863f0c2c672431d863a0c341838cd8863b0c2c673430d999e000c668430b99ba0b0c66f430785ea0c0c66542f585f20bd465d42f985fa0be465542fd860a0bf464e4305860a0c1c82e905b18ed0c1e0058c84860b0bcc649430385ea0bec65c42f585f20bd465442f985fa0be464d42fd85fa0c0c82d905918e90c0e0058c8285fb0bcc64842fb85ea0bdc65342f585f20bd464c42f985f20bec82c905718e50bee0058c8085f30bcc64742f785ea325c17b82f920aa414c63742f9801631f217bc2f319150bd617a82f720ae415463842f7801631fa17acc8d05e72dfc644400b96f631ea004c0091816002a178c0091812002a177c009180e002a175c009180a002a171c00917fa002a003c00917d2002a002c0051756001a167c0051752001a163c005174e001a001c005174a001a000c0011746000a162c0011742000a161c001173e000a160c001173a000a15fcb8116fa2e5a15ecb7f16f62e5215dcb7d17022e4a15ccb7b16fe2e4215bc00b16da002215ac859000d0ace42b80068563215400342af90a6001a152c851000d0a7e42680068537212c00342979092001a14ac81500050a1e4088002850b202c00142839012000a140c7fd001509fe354800684fb1a9c003427b8d4a001a13bc6a3000d097e350800684b71a7c003424b8d3a001a116c69b000d088634c8006843b1a5c00342158cba000a107c65b0005083632c800283fb169c00341fb8b4a001a0fcc5a3000d07de2d0800683e3167400341ef8b36001a0f3c599000d074e2cb80068353165400341a38aca000a0d0c55d0005067e2ad80028327155c001418b8aa6001a0bdc54f000d05e62a3800682ef151400341758a86001a0b9c507000505c6282800282df1404001416d89fe000a0b5c00709fa00120b4c00709f600120aac00709f200120a9c00709ee00120a8c00709ea00120a7c00709e6001209fc00309de000209ec00309da000209dc00309d6000209cc00309d2000209bc00309ce000209ac00309ca0002094c00909c6002a08dc00909c2002a08ac00909be002a088c00909ba002a085c00909b6002a084c4d70011040e26a800881fb134c00440eb895a0022074c4ab001103961da800881c70ecc00440e1858e001206fc2c300090376160800481b70afc00240d9857a001206bc2bb0009035615c8004817b09f400040bb84f6000205cc179000902de0bb8004816b05d400240b382e60012058c171000902be0b78004815b05b4002409582d60012044c169000901ee09d800080f302f400240778172001203ac0b7000901c605a800480df02cc002406d81620012031c0af0009016e056800480af01ec000405580f2000201bc077000100d60378004806701b4002403180620002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x276c00c803d006a00ac013827b171e2e1425f87c90b5e1ec43f984ec84f702a401e8b85006a00ac01382c1021202a44ed803d170a00d4015802705820da200cc0a90b22041c27e801884e711e45f1846e84e328dc5c6425b852a136a114c2b1056a223a112c7c90b5e1812111c2970536223a10ecb850f92040a0fbc8b5115a224a0b3c43f10c6224a081cb850d66096c35840a784fa2e12051c0a3171902965c688370562028e5198c6b146d006626480a9020e164401e803f006a0104015802d004e00a400d800d014a029c00c83ab089e028c0b38b8f09aa040a094c1f70251085e13d825f0d5d040e5c28a9b13b6218c4498103170a2a6c3e485af0fe612a431586b304b613e2081cb87036a112c081830f15862f541d481150899059e05180a9007a2e1401a802b004e0b04084ca9b10c613ac3e485af0fe629fc3dc87330639028e016802b007e00f45c28029004e00d40548107001a006c2c880a5014e00641d58507171e2a6c26a8273099201041608109014504a629f82be8213276c08385910b5e1fcc312821d02122e1c1d4812904e208941118217036210e40b3421d917222c4449421b843a2e12051c02d005600fc01e8b850052009c01a80a90b22141c5c78a9b09aa276c5c384c900820b040da844b0872028c10d822902cd141e16089db06d113de27b872d08fd0da62c883690f9216bc3f987b0899302a426481070b22276c27e44c9807a2e1426480a9006a00ac013850709d909f613e82770d5d14364e189ad06dd13d624a84f313860dba264c0a90b2200d401580270582276c26484bf171e14341b444c9815200f45c2803b008200b401484c9015200f45c2803b006a0104015802d004e00a4160849513b6164427a836889932e3c221c4d509e50416273895c815300f401f8041005a00a400182c10b26110c05481050a822e1456084c8820b02a42218b83020a164c01e8b85007e00d4020802b005a009c0148b87036a112c5ea8b8d014608a410d8543170e06d42258bd5171e275c25f8b8f170a0b0454d84d502cd150e55d84c88a832e3c25f8b8f09aa0abe5c28a9b0f921374359825b13ae145c15784cd099514fe15782b3111d14c62dd88610c0a224c27cc1f1087d13362b581a1057e20d44b244c99536218c54044ab90c6145c4498a83087e0854142856b0575126638d866482cf2e143e48b8d10862e3c0b3856f17122e2c21e816482cf2e1426584c882cb121423a40a9888600f45c280a902ca010401f8029005a00ec5c7803d170a12fc26a8a9b05822e143e4860309ba16cc26541659536218c5608a8081532e0c082803d170a00d40158027170e06d422584ed02c61262051c01d0036003c00680a302ca02a42288166888700d401e802b004e01045c18593020a00fc1608443170a14c44eb8b8500060da425589d70bea174c4db89c1073e1ec43d787db0e62140c273883b10be257429f852689572a6c5c287c913ae1374359851704b60abc2698835057e15ac26544439706164c082803d170a13e401e8b85001a12ac01a802b004e0b042218a9b09a1110e5c381b50896110c0b18439099913e654d886309f114fe46e84d6855f07dc157453d970e110422545319536218c2758ac1150113ae5c381b50896058c5ea8ac309d5149e46a8c1711a514965648b6886d32e1c0da844b0886058c21c8369098a2e3463589151086257228fc8a31166224a28bc89118a2223a288c97d17350bbe81782ef2061143e24a84f313862fec1ba44ff89fe2e0a27bc4e7163613da286c03d0a0f2e143e485af0fe61ec210ec21d04421aba282c68b09cd13f65c1853709f9140e399873105751336160800d0999139e48a84e68a032e0c2ed85eb0c5513fe3128c250c4d13f65c187eb0b5e189227dc72f0e5a0aea27cc2c1001a12ac18e8a7e89ef1db44ae872f0e5a20ec15d44f5970e27742c884f30fe6135424e8b8f171a10e40d88163044612ba279c7c90b5e180a278c7c90fd616bc3d844ef90c62e1454d8b8709da09bc3e4849509521ec453f85b3063a08545c782bb17f60a141ba89c3112113b64318a9b08962b0c54041a383460aea275cb8d13ea0da2261c7c9098513564d684d489d30aec106c20d0d61139e48982ba836b06d45c344e583f2097c15f44e391b623745cd44e18c06309430044df938626b41b841fb83f60afa26ec6b11709136e10a82ba89af2c3c58a8b9a89ab270c5c5832706dd0abe15782be89a7259462f895e89a32b04431831d15111276421849c899b12ac26244ad919a314446544958f92125224cc439171a110c2c982c1001a126425f84ac893310e45c68843007a2e1401f803b00660104016802700520b043e4849509320e9424e86030b66133401e84a8899b30bc265c66f0576217c410889089931ac45c244c5971a11141b444c38e521ed2260c287057512e63948b8e89630bbc25844af8e5211fa256cb8f06d21114255c9150b661ccc2b444a9970a1f2424844a588e62e3a24ec9c3171610f41b74499892a0d041b885af1386180a24ac9ad0b76180a248cb850a3a2a6c358448f970e058421c833a890f257414f896288ff2c6c3b6446b82c20f72233c68f057511865c3868d0dad115e4b28c4f12c5114e5628ac7089706bc5c3444593fa27fc15d443f91be236415f443d86560c9c4ae843b962e) (ReplayFast.packedGroup 6 0x27d4570444f93da27bc15d444d8d662e12221cb0d15f62e242448b8e841f2e3c4f98ae5041e287a21ecb830c52045c1f0c635057d0eae0ec81db05710dc65c28181170a051c0dc819a86d308cc0a38208868303c43e4804f17090c765c4848b046e0812187c1db00f90abe439887705750a5e0628b8280d714ec0358b8683a70f1c1e282b8823310742108b98822f2e0c31481d30c49029611a82bc807b3f4c5238fd480672a4c4358a7e80572e241018bb7040d00a636b8b86804f0f9c5ea83e0803300f400c8b850f9216bc3f287b08033045c015803d0582029400c8b8f097e2e1454d87c90fde12a43d887b5041e16cc15d886b15822a0200ccb830066009c014834100320462052cb83022e2e3c015803d170a00cc01380290582029408c87e90f9212fc54d87b50e4e1c9415d886b13da29fa135c7c9055d097e2d8899c822f045c01e8b850f9209aa08bc03d170a00a4013803304be045c052829709850bbe3f287290f650ad63e487ae856326044bd82be855f16bc3f587b084bf00f45c287c904be09aa141cbd3036109ae2d787e50e521eca133c78f1735097e01e8b850052009c019801904be2e1c5c181190ff2130a12fcb8302322e1413787c90e521ed211cc43f1129029e2738ae0814727e44fb82ba808321ac448403f887e224a01dcde31bf100b671682391c5d00ae01d80410052009c01980a70056045c016803f09be00f45c287c915362e2c14281030145096e60a862e822f045c5c1402b807a00fc01d8041000600b401482c100562e145c78a9b09aa1f2426e825b055e064c265425b8c0616cc26540a390c216c444986050c6610fa01ac283050e2242015c0350056028c12f87f50b1e096a12fc7290056028c01a8685163600a4020803d0066009c0538b8302321fe45c28a9b0dca1dd412f86b484b71a1425740358146096c01582c10006276c3fa858f0069096e05180330052009c05382c1000600ac5c181190ff2275c01a8587057e10fc41a839f10c6149a01ac0350a0a13da015c03d170a2a6c0154229970e06d45ea844a842f28d46268a38821b138c44940359636121c4b1895d057e20ec0fe84fb0ee500ae0518729007a2e143e480350082000c015802705822c6c11489db0b5e1f942c782170eda058c0da810d0c5618cc15f8487041a139a114c729007a2e143e48b87014e00cc01380291706046413787b4842f2e1410d82170ee908963378664835323c41b84167a0120bac80540a3805200f45c287c90146029c01f8033008200b401382c1044a000c1338b8515362e1408186b30dce1bac29b89db0fd616bc0d482bf106a08a45648167136e270428684d71736245c12d4267970a2e0c08c826b0f6216cc54d84d084b725e44b342298a6e276c3f585af045206a60d481f10c6108a615f843f106a218c46b4225814600f45c2803b0082000c01680290f9208944ed84f309ea1fac2d789b71382182c5c586370c660cac54d81030d660afc375883509ae259c4bc8b9b00121492112c03d014600cc0148027014e0b045c1811904d62e143e487b10b662a6c26840a3814e00f401f803b006600d4020802b005a009c01482c105622e1c1778b85000608a45c28b8705de1f2400185af0146099c3d840a3970a2e1c17787c9063a2e344ed81b50896114c0b1830f06d208940f88a9b0146210c2564229971e2a6c26a822902c206c421c8449095208742554229970a2e1c3e489db171a08a45e981b1158e0c3c11281f104b60eaa114cb8d170a1f244ed81b50896114c0b1830f044a07c412d8228856300a4015803b007a2e145c387c9004e00cc05382ef006a010401682c108862e3c18e8b8705de13845c68b870a1a2e2c4eb8843087a0ac41318bd3170606c42d78ac7061e0ad430543ab8a2e2e14114821b02520afc266881909d1096e42182b4845308745c68b8502520afc22b84cd0452096c35843718c722782082c843162e04121b4cb8d135a0ac424e431d970e05840da82670b5e1ec2177cb8304c6046215ac61109590ac65c681b508a6058c262858b052b04645c140a7814e00f4014803b008200645c2803f005a2a6c14a42978fea1fe41a0429589be2e143e48103171614c4142c37117ee0db213dcf171e5508567c582e31f19067e5608a88821340ac13d40a7805200b401d8041007a00645c2849506da0dc45fb8b8a814b00f401f8035008200ac01382c1052a02945c284a90f922a6c276886314fe08543f487b50f62067c2e982bb050a145a052c0a7007a00fc14a80a5171e006401d8035008200ac016802700520b045c2850f09de2e0a053c029005a00ec01f8019007a02945c780410006029c5c28a9b09be218c44988d90f92087415f8b8b03e204242dd8604852b02945c784bf005a00640528b8f007a2e1401f803b008200a40018a9b014e137c5c78b850f922e2c08485bb10c2181444981f111b2040c15f411397f211da084c32706d9029e5c2849506da0c9c5c540a58052009c019803d0032044c4ea803d170a02941608029004e00ac01a80330032042408940a5858200a4013802b006a00cc01e801902260da45c240a38a2e147c05280a3014e0afa089cb87170a2e0c089826f0e521f243da40a9921a245c1b64019807a2e14054801909e108a6111822904e109f6177903484f70bbc81940198152))) (q (ReplayFast.packedGroup 6 0xfa427684ef1d2a137c75244ef89de3aca276c4ed1d810cfe732833e874f398c1d343879cc20e1a278ce5d06f90fa62d283e909e2396c27c8e6a89e313c473c45a59c8a168e71885a19c36167e703859d9bee166e6f085999b9a0f461d08db8876b357c19b43a189d616641e883b51b0235741d045999b5236aa275cd4709c33474698430599620c12200ccaf06090e56200839509c2411a1cac395209d100620084eb09c24112275c3952099059e0b3900709d63ff20b3c167202113ce279900509d63fea279c167201d135e26b900309d63fe226bc16720190ffe1ff83a51f110ffe10a8f9687fb0ff41d28f8687fb08547ca43fb87f60e947c143fb842a3e421eac3d507f6137c75643fb89de3aea1eac4ed1d910f4e1e983d509be3aaa1eac4ef1d710f4e2768ec687930f241e984df1d510f4e2778eb6879313b476243b7876e0f2426f8ea6879313bc75a43b789da3b0a19fc33f076e13e473943b789e23a021d3c3ff074e13e473843a789e239fa1c3c3fd070e13e4737438789e239f21bec3fb06fa13e4736437d89e239ea1b5c36b07aa031c6c283c886d736a46d74337866e0f4c1db83a71b050cde6d48dac860b0e1c26b830506fa0cdc1b584f2829319f40a48b888b2f27cc338872104f10c3e161809f061d0506162818702b60502178c2f116b101f6161808500f9165616180c1013e01f21b4c369171111de16282248857272c4eb89d5052e0dd2004c00916d10d0e002834283330b142154197970a065c5e7819888e72e3c23b8bfb08e508361068b84817f0b1c05f459188ee2e3a237c46f171d11e623c8b8e87bb0f745c6457f8e862e222bec741171115ee36f8b868af31ae45c24345868a2e2a2bbc001102d15ce5198b8c8ae328ec5c6456d946a2e322b4c00510b9159e5188b8c8acb28e45c644cf85e2133a2b1c2c70b5102862c98b7f01410a2600082888ac30b8c4f0420384062e222afc2c5028108061008b88868f0d1c5c5434986922e2a1a6c34d17150d2e1a58b8a8abb0b0c03e4039858200e20d8c1b1170d0f7e1ef8b8c87cf0f9c5c643e587ca2e321f1c3e3171906b60d68b86833b06745c2455b832e2e12039c00300e515660cc8b848337066c5c24279858a1992003c00704f107fe0ff8b88841308245c44207840e2e22102c2051711155e3588b848aab0bc45ac455395ca2e3a2a8cae9171d153e0048b688a9b2b845c7454b8e7e2e222a4caeb171d151e5738b8e8a8b2b8c5c7410f821e2e0a238c471171d14e63158b828a470b0c2b444d98c5e2e0a1f8c62517050fae3138b82876318a45c1438b80121362186c3eb07e22e62179caa508862872028c0510a462e12063c3b1018e358c07f8d591ab6359431d8d451a9234cc1868d190b7a346a063c539071635146a182f30716350c29c80c7061a34d468e838709ae0c141be833709e60dac6578baf19610bce6978d3305e60c32063cd19018e346a2a1cf4305623d120cac1951709150606780cd057114266ee86ed1bbd122616088650a6a14221b0cb870dca0d82214cb870852122437482be8a7f2a146298a7c89e713cc661438b87163532274c4e9204914ee27490228a730e2c6a74305860a33ba26bc4d719fd14c65c4877f0e8514967ff8abb20010c6e779831b1de906ae16183290355147e71687831c5d143e71687891c5d141e29088968a0b10541c2837489fb1bec0eb82bf09f7001415e44f99cd209bc73344f79c7638b45f38e2e89eb3bcc4708ef486db0db45e1837687331fac3d643978b861eb2035c06b0a722e0a1c7ca95099106ce0d98b8686ff0dcc5f7836c86730dec1cc83768643163c23f431f8882060420c426f863e09bc3f78b86863f1fcc5c143038b1e1892139c273171d00a65c3869100510bf65c2814904a6065217cc35917150bde16085088293052433d8b8485eb218c549889881eb2e243a38c310e8503ce5c48af90ce21cfa005c2f709ea0bd417c830b1b160bf41c7837f00160c0c18f83211ad635646b68d19067203cc68d8d5b0b9233b2079ccf31a0e03d468d8d191ab6356467d8cfd01e6183c5c140f59a2a340c6898d291a7603d46a8437f86fe348c1cb80ff1a6d0e3e1cb80ff071e34ec6a9800b1ad913d66d48db285ef371c6e284f51b6a0bdc6db44f58616361c1e783d9076736a46d8430b876613d41c58d5306160e3c69e44f59ad20e2c6a68d431a8a359c6ad8bcd1ab10e2e1858d391a6e0ce4186c2fb1a3d0c2e17d837f1a490bee1c584f509ee0c2c18684f305f513de1828cf089eb135c68044f389e62e0c65f8539198113ce65f806b198113c673a80071ced13be75780051d6113b675e88671d7d0e962768b831efa0e947bf44ed9efa276c7bf44eb9fee2a9c7fa44e9a042110c80f44e1a0820bc48214395a0920024825438f86fe34a41ca84d7063e34121bfc38f09c20c141bf44e189ae340a26fcea1108a3a8a26ec159037206ca26dcb87037a016422544d799f6164c67e41af9ab2356c329864d057d06ae045807c812b2e1c0d58095035d134628e89ad0a2d13365c78af90e322ba2265c77f0efa10fa264ca8518aa29fa262c745171112be4318a93150512ae5c185830c4e07e43b9449d9fa60fbc7ea4495970e1b6c244818b057d12265c3802904421b6a23acb8900f201d4101445788ea2e3a229cb8f162e) (q (ReplayFast.packedGroup 6 0x1af67cc83c31f3514966be81491afd10062928b8d20021af439b4305860a1484200474d9ede270c7b64749a07e0e523a3c30b018d1d162848db68957297c52e82be8893112421c8a8088cf2e0c2c184ab0eda14cc233474380be27445c1474193d62bb239acb1b165211e20b7c043007105b60b7816d07e105d629c817507e1199e39a8c190ccd1cfe5c182bf0a5a10f224acb87158214dc24a473d970618cc2c185388cdb2e240a881550cee19b413f84c48e7710e420c4739912e22642908aa703291cde5608b868ccf2e243be86668e6b2e243be867709891c8e4218a3c85e32a5c17842a591260a9444846e5855a0a2214dc2b30536258227fcb830b1e13fa361c43f0d860afa1b1cb870dca1a141b14721887e0afc41388988dcf1b9c44c47118b1e1de204dc09b00fd002658a80088e1f1b9415f470d8b1e25720e5cddd0396377a384ce2d0f1a38ba19bc5091b9613aa17dc5890ed903fe17d80ff066d00de01b8344826704cc00347079da63b9a381cddd0e06377a382cfd314be3f52380cddd0382377a37fcfb11f8d1bf61d983d882ef2e1c014869102ed1bee7028e0c8df338b43c88e2e8def1dcc116876c80132af400446f588922e1a379c2e105b60ae204ec09d017d1bc64678c4b11a11bbe29688ce8ddb3a444168e928dd7161c4b181fd0ee515ee4b381ef12b90c8658d858f064208b43b9417782ee15ea36ec77b0db91b9e60888968d3b1df434e46e184f20aea13bc27709891b7e22784ae8dbb1e045cd46db9e763d4203fc07f0ab91b661cf8b828daf019432c46c7887e0afc41a88d48d8b0e141b746c3904e2252219caa508651b067e58fde8d7f0be415e46bd9ffe112480046b98be6178c13e85f5076604241ec4577907620844f685768d6f1dfc15f46b586e62fc41b744879c1a38820fdcb830b1e258c24381fb0a710bd621f82bf104e0bd2359c77f0b0e1dca358cb8313aa2e0c2c7853707e11abe2b785228a37146c449818b08991ab6342877d0ee90ec626c8c21076116165c186330b0a14e2355c48508e11aa628e8aa511211a9e330866c8d4b086410f833a8d47032406582b88d432ab45458a868d3f07940f186408d3b1a243ba469b957a153a300c43f0f16180234cc1e103be190234bc5830c6618c234ac51305ed1a4e0c182b8842f085c5c644959196233c14d84948d1b145417b467f85720eac33d43c3940a2e3c1e189fb171919f60a2815d0abd19ee0a2817d0abd079e0f381f90a7119b65128a23104e19dc15f46678cee15f2332c9e713d20aea331c8210aed050615c83ab028119865218a45057d197e13787b288972e140de804d032d0a0e5c382830895197654a8a8884cb09741328b988cb70a3c14446598086032c0bf80388caf2e3c24281e108ad19565c5848501160d12327c1e503c60ae2324c3c1077e0ae2323c1b9037a0af2013c0271719191612b82ee8c872e1412981450329011602281890071190617282e7057118fe4f889f3057518062718785087d176e4f8883b0aed175e2e387ac8b9f3f5c26b45cd9f5a3f222e4cfad1f850fee7cf8f7307f516ae7a48f5c8b533c7c79c45a79e3e3cca2d2cef91e1d168e1be8ee28b433b3c77144f19d9e3ba2276c4f109d9167e7198e468b3b38cc726459b893238722ccce091c3913f67048e2288a311446fc43a18742375227ccdbb1ba913be1d08dce89d736ec6e744e989be3f642ed8fc089bf0ffc2ed8fc487ff0ffc26f85d71f410ffe1ff8fae89bf0fa41fd85cf1ee90fa61db85cd1ebd0ede1db85c91e950ede1db85ab1e690ede1db85a91e410ede1db85a71e210ede1db84f91df50ede1be84ef1dc90df626f837d076e0fa474c44df89be3b421bec4e906fa169472f44e989c2168c72444e1898e168471a44c78932167c70f449989321674705449988a2166c6fd445187a216646f243d187420f446e843238586004c206832287430ed41d08dbc835326dc17181a88753275c1d443af8de6073c27e427593d20b1434686710931089616289f30e620892055c27501550a8e1d782a28543114415044a3898e128a17dc2fb0c010cde17d8d49066e13ac6b043b585f60ed42708d4a82cf059c27445f782ce17da2f9c5f30bed18f67e88fe48c733f3c7f246379fa23f8a317cfcf1fc518b67d38fba8c573e9c7dc46299ed20ff2313cf3f1ead18967a08f548c473cfc7aa461f9e2e3cb230eceef1e09186e7788f048c333bc4783461787aa3b6a19fce53067d185672a833e8c2738ac71f46119c5238fa307ce2b1c8118367008e148017002c6f84609801637ba300cd4907690bee30082fb1a41180668e8d34872b40e41ca43d9a06e0e521e7d03920790ece81b903c818f031c6ec436b818e375a005c0c70016376a185c36b1b7d031e30083b307b20f3c063830b1b1118061b58dc28bfb0dac6e04395a0760e5213ed02d04f913a680e84e88bef406c274453ba03214ea2fad0170a75059e7f981668be73fc40b344f39fde13ca2f1cfed09e5135e7f584d68bbb3fa426b45db9f560ffe2eb8f9c87fb3dec1ff43a59ef20ff210acf77042a0e947c24215842a3e4a2ebc5cf0bae3dc41d28f808baf08547c745cf9eb617367a385c99e6216ae78e85a99e1a169e77b84f99dc213be26f8ecc87ab3a7c1ea43d39d3a0f4a1e4ce9b079113b674b83b689bf) (ReplayFast.packedGroup 6 0x2e3c48b854c8c5b396412b8e56818f18b4063888d1ba5031e0638dea911b37746ef8dcb17be372237ac6f5156e2e32445c5b70d291b8631f86e0911312fc443c3270d8922162218348877b16bc5c1415f83b20ef40af48839712024c129820117c207fa1a5c58f02e9035e06a80d70695037e07080df0695220606e834485530aa4144446b971a126c235487f90da278c55c8a93151121f650f8c47144521ee2df85c1057521e60df81bb173121a64f5850315d902fe4eb89cb06ed01be037807700b602fa42ecdb709f22e146f38de90e0237242754839859620e242dc7e50b5e14e2426c7e50b5e1ee2207c917081d14464ba85109093024c100484795de2e6a41cc38106ed18ae41086a88c2707c442444ff9fb613ca104cb8313aa13fa103c20717760822307c7e50f59157e309860f1c5a38bc7128be71c3107c630281f10c050ff61fe855e87930ff43154387870e0f221b5c36b1bd518b60638dec8abf157c31647d78abe3eda1f4c2151e923d8a1eac3fb0dda0c1429283e887a70f4c37683d51db91f561e98ed88f3f0f4c76b4215842a1e7a1d2cf6707491bd656586f484af1f5c12b87d517111f5e3eb8b848f430544423436786ce2e3233ec1870f41199e3338b8885230a3c1488a93113115de43585768bb7244c2ed42d982fa19f2022c2d900890c8e006832285bb0b74426479b80be20e2091c3bf0245122628a8488893b3f4c7ea849d0f3506d60da8b868013274c00444f98bfa13e242cc87d10f60aea42bcb170a910a9654d82a490ab2c6c2a3485387760ef415c4851971e074c238484f8a32225a426c3bb0dc9212e7b283a4884b10942674849854a0afa423c6610cee287a420c67104f1142e28582f6907f0e7c1bc46298c5218aa41cc0c302fe05ba411c3d108a200ec3808dc880c7208c5c5405b80b6018c1024299905a0a62419c9e3156e19723a4cfa90b9a3f842fb827d0e9204242fa84f31fb63f7401e8fbf0b9120c67a6882f8f3e3d8410a482b8f92207a414c8250f591c3e52a8fd480ef01d403c820480df01bc03b82048dd31ba438748258e4e1c9415d409d8046008400d80a50139208e7a1835f1e89049e6ad8d59024e1e245c1481f8f6230fc3d7481d9de62fd477a45ab8b560fea40dc7d90f7e1eca40cc38117151c5e3d68c270f691abe3b98c330ee116d638b858d0d5d0d9e55b8366865b16d42b787170659205e70c851f1c4238da3bdcb850a3a1dea26ecfdf0bc508ce26e8b86813b107c04e40a5846602923c9c327090a11ea06cc3dd01b20f92397cb8f09360774239447f8b1a1cbc23f450f9216243c15d432d921e0c362c68522859338b4717850f0f262e6a091c32d051e0b2437241218242048c186841e89ef38f427b8e191c412056147830890271c2437c82be8f370fd45cc41d59c5a1e6c71741d183a207545cc48118182030c15c480f9ea23f7c7b28fcb074a20362af8fb48fef2e140c187f69017110419d480981260d22403cbeb069120165c6843907b90fde1fb8a471719171e2e385c50575200e0a48a1a90031ca458d8aec8fff0b8c5cd47fd8fca1db23fbcb8508461fda3fcc4ab00060af23e8c7d1170d1fde02781948fe72be457647ef970e06c45d981b28fdb2e240a2825304011fa654d8a888fbf26bc1a247db89b62e0a3e8c0590f9f098c19d45d78fc6175a143c0910691068e25f840e82e705cc14381a28c6713d477e41d7963215320e7cddd1bbe073c0eb82bc87c318cc1f047c7832a02c42ad40b3840202cc10246578242048c5cc4591971e16441e3865703a516465c784850b2211e40ef840c8caf103432b47c5882a1b12346c5c10a661a323ddc48506891eae4db89c117350c2e2928dcb170e2e146db87010616374c6f346b988021ae226fc74d0d7a0c14376852509bd18a63a6862887f71af43a683fa8b9f10042e745dd880217721ffc5250d7a1d3418286ed07fe3f2210ac74d042917f629285fc89db1bb4276437d8a4a1bb4182837d1dd10f2637683c889c3149418284e11c990f4e37683d28c2f1bb430b436b8a4a0daa3d4c52506150e8618285250741031e29280c68b470c1429286ed0b45166e29283050b35131e2928305098d13be182852509dd1e9e182852509c2391a228c525060a11421e8c525060a0f421dac525060a0ed207fc525060a03fa24cc525060a1264711460d801618322f9c4010be5059e20081668bef10042fb44f3880213ca2f1c4010bc518b635e862c8c571af431543a58e9a0e921fec74d1ed60ff23cfc6bd1f45157e35e8fa4893f16cc2db82ba886b27042aa4269893e10d41d18269097a0e2a0afc15f0abd1e6e3cf879b057d1e965c487130f471dfc07a47a18872057419d4579970a15e4617844c836b06b45ed81b48f3b14dc56288ca8f3338b41248e2e8f2f1ca43da479585a20b5c15c478b971e1ca458d854c8f13356c31d8d588f0b052433c82088f031ca43f287ac8ef71f3c2ab476f9fa612ac7ea476b860a14941e8803b08a214246e54761862a0c5c5cc475f939626723aecb89011a08d4104475b86363b9c7658ed28eb309f42fa81090e911d5e3b78c390ed90bee3f2872705f51d5642f886505751d4e52383f917191d465498a868e8f024c5c4460993ae272c142400b8a4a18243a88dc90e9e1d1c005475186d6002a3a7c7011b69)))) (q (q (ReplayFast.packedGroup 6 0x52e0a4814a935f0c9c47549a990d62a0235ac327070a1ad23fec58f0ff91c46591868f0e210a9e153828892170b5c485430f81160c3a4d3cb8d0d1e1bb20f1c1e303ca1e52321cb8502fa190a4d2cb830fca2422040c09901011e9e0bf817d057113b63d384ec921705fc485499f9c8624b22accb230fc615624cdce370b3913867978f3680a72e1c5c187eb00a5137e79784de86cb0c9c1b2438789c20e1a4c4c713131114a63308570887b2e0c1f08529087920e601d84fc8eaf0c9c41c425f90da273c12f45f58bc617742fa45598d221d5a0cdc19b175a1562185c30b123d217642e891e92473bfc491496f8b5e1f944b749998fc61c5a4cac51f1c6d26461c48308931f0e041ba47d3952e1f4c21a412b9ab604ac6ac475193d61d423eec7dd0f6d262e3e1849f0f5d04be43d860e825b3564096812e93131f0c3db4987971a290c41b8570930b21d44ad43978fca0e5a4c1c7d71f9518b67798ef5115a18b24becfcb074a20324a8cdb7170a2e1c6e5870112a118ce319892292f33b9c4a949758b7a1eb2407c80f005a38da4b8ce4f074d25be38987c30f6525b6412896b8fca1c5a4b4c6490e5d259e3f188250e2d25966f3891e92b72a046328a7c92ab113c54243af875e377a4a9cefd12452546275803a929b077c0f082b8929709740034947828e06724a2c051009e22424a0cf231e6d24fe394871689bf18bc79d84de8407080c5e78204927b00ec707453b8076166226cc58309b1042629d810892773bf44918f229273198413849078e9a0014409480f9c1e241a26fc80f09bd24de39589358fc61c5a499c005035d1d6640690150eb124c61c38e0f1c96241e70c88171c42241a497cf37106124b67258386810302042ae47599f963f7c2f18758825f04bc5cc448384aa120a360c62f101a1b0426f492b8a32224a257c9e3156e12ba1b1cb870fc60d8a1fbcfd307ee3f52494c9eb0cb9011602f80c300890bde43d82bb0a660bda493c9f50fd11a0e334868304f124962d285a68b171fac1cc8c3b0f61014e5c18b8700a614dc4ea858a8b4b16842d248ff970627542c785388fd3218c3f448fd8e5a14ae345827888532e1428e8a9b02050d861b08b87057e14ac21448fb91d2235a477c9e30cb91bb63768b8c8ea71a2c3a9482389e61d622fac1670a7617d23b5ca9310c62a2239fc9d90a9d1cf639e873e82bf05140af44d982d205541f084d9182a1cf23a6ce2d048a38ba294cc2109b1142e294850b05751d265c686610ae2085c41b86fd8d120afa029c2af00a51bb659183668d572e3c19386aa892b0b1c15f4053970e14dc4ea81170929006600c80528b47168c2d246bd91a2305446a46b98a661a52316c8e7057d17d613e81090df914962fa810887f723ec477882287ab23fc3a4421591fa23ec4778214876f23f447788fb07a90c1647e88ef11f618b41fd86ed060a14941db8f5c89d323ec477876a89bf23fc35c44d791f623bc47e862d09bd100647e88fb11de18b420085250d7a1d34376830509d2135a1ffc8fd11f623bc31683fe8b4b23f42d2437d91f623bc316837c89c323bc47d84e08c3f23f430f427b91fa09ea1d0c8ef0741168e47788fb0b45166e47788fb0b35131e47788fb098d13be47784ee8f4f23bc47d87a688a323bc47d845087a323bc1e840ff91de03fa01dc8fb0075126647d88ef0931183647d860c801723ec0058e011c2d09f647f827c821323fc084492391fa3c4a490c8fb1bfd247e47d8dfc923b23f478a419f952627ac431819e84b7096c29c45b5893e16d2029c0530071246e5c7847917ca11c248cc36f178e0dda2b2cb8d0d0e29142b246b78efa1ada485c047117524265c185af13aa161439f475991fe17dc3ac44ab805a38621fbc3f7058e12aa483ce391c0a1662482ca9514fd1d1e57c87471715240e47d88ef09de00ec3a784508b3b16741c34901952627ac53f481d903a3b7a47fd027165240a247ecf0917160cac78546d99c4e13da305cb8911b2237c21f84e58aea13942bf4607971e27d42a8457f8c0e303c30542778b7a16bc36c8284849309fc13b42458492091415e44e58a9613942bf48fb9be61cac6fa48c59f8e3d3446248f9901a3f2a349c1850d25167e2cf84ec91ef169c2d5475d9712094c3ae48f586ea2fcc1b948f3873e03141ba48e38b76238a40cc917121a20641ba48f1935a270c1bb43b5876a23be68c85bd1a3523b63cf8eea91d70e14062837290d721ac43882ba91d31c6c38e82ba91cb102c11f8760876b0ed407f87891a89238e3e487b08acb09c462785648b7316e434a48d78f861eba467c71f0f5d231e1c38e371c9523164178fb080eb0d1403a834c842b18b410a85250dda0c141db8f62870f18b41c343d58c5a0f52276c62d09d90e9e31683a68c2b18b430a433f8c5a0cfa2d1c62d0b45230e1c98b8a9177033c02f8038916f11f4240887891671a2c2cb47b98b5e1f0c3dc475393de210237dce3b09ee147c37d43f787ee1d4c15e470b9bba1c2c6ef48ad9de623bc77a47f98ea61fe2358c6b10fea2e0a241c483099d15ce5c6856718c615ca3e5c7bd0f962e6a455c005057d1fe61fb87f89153023407840af815e0f9a2c5c58b07e10276046809c914b04dc09d866f0d161b82451c9f308ed08de11b82311731227e37a8ab708d522763478278912f) (q (ReplayFast.packedGroup 6 0xa341544a79981e22520e3c1bb038e0c1a143cb8b09160d6c1434a7788ee19bc0b18a5914eb07043f745318aea14c2539c51310e229c44f58a9303ee2a22538c871111529be5c689f5156e1daa092c261024a001a51dc39f1475201e4038a8094db091c0d6cbd9035923ce2de85bb06e921761c288f28f17058c19d47858f162e3a179c78505e50cde19b885c90ab2e3c486878b90aa319c3c549e18c7e2e3a2cac71f15f2154a043c0870b290a7e14f82b3119925fe0488182923713847a941b5888612142a840b788862be448d40af84de1ca438b40ad815e0f72044c08903fe02dc05681b492ef25dc4bf8b9a870f3efc3eb8fcb070d27762cd89e10b3d0c161828f1a83331cc40cc428b85160aa23f9c5c90b9d0c2624c892c85473d3c417414d85260c220a5c71f0fe502c60a5829905460532044c089016206d2038c09100e2060a424c9dd057908be5c48253109107465c38647057a05643f741b982c2098c11741b783a201ca0abc157036d06ce0dc8157036501fe04c807e94d72be431f8aec94d3191c3f747f9970e060422087f8900f31a453f4071971601e44038070866f17f45c38dcb1ba60cda533ce0d1c4e1bea4e6cb8d158a2732532c9cb10ea210c465407180f201c41a34a61905a2a4c28b42f7855e0bda52fc1370cd526564518a4a89330ed42fe8dd312ca383c24c89950075296628e8aa50d7520fe1c2883e8e3b1c742914a57970e06cc06c864686431f94190484f91be213a4f8c4c713e1066e0cd8b8494ab0e8c1cd887894a70ae432088ba94a316fc3d647878f0e1802527cecb13f525f67a6897c8b0316042914805907a198a0e7c3b91009072e006840d011615720e2cddd1bbe073c5c28509170e072c0e241d7971e1ca40eb4a4d8e5215322cec863156e167212fc9ad121a097a3fcc1bd00ba0a0a178c7cd15e60bc22cec84313aa232a255c327112d0f5616f8276870f3ecc1ea403b876a17f46e9896509d600ec3fc8e051712131c1c384ab0b3916164eb839f0b0923be34682ba889b1474226438b93862462040c08105710d3e1ab834e8623111444e4081929a2044040410d90c60432123c26f048d05d64e781748557077470c423d86260c6411e426d84da0e2a0fdc2ab06260c420bac17503f506de0c08647036d090e351836e847b090c11e48598dd21b8a052c85911dd01be052806f0579292e3e48a4890ab2e3c39488549493127c3d741c5838a0af251ec3f507de2e6251dc54106e928e605a81fe946f1f242d787b08d97098c24741878312061a123c1630d960cea121c24704860af2387c1df05b10cde19b874f12c919d63878fd280fb078403e408d8cea2914510406f811a01ba51ac875106528ce06e80a487e301ac03483f094631f0447487ae945f108c18f433789f2259419b87a081b71f9418140d581aa036c1884187830e0ae2516c069073e2384188480193d62002515c86314532a4c4f18a888f8f380c70687c71711289e3d78c290f69288e3e185bb0f5d287e71b83a6943b237c1fb4a1b81fe25bc6a242718ae230dc13849b58f3e26d2340c06b095919ae340866b0dc1284e54988631505283e31d80f0941b16bc4c4416d93de113c5c187e502d9282e2c78772941321e40cb4a0580ee0af2303cb8f0e522c643034a039e02187a3a8c8630ea128062cf851f09d9166e276859b0a3e167a4ffc9970f5927ee76f84f50b490ebe37c8799075d27e61c4891891cb127c4c448179c1a205a198c41511c90b6e16d833091af127c46b48139026000c3a643cf879e0e524b1c963189625824fbc7c30b762712356c43f0d591a163f187130d0916262c483f08f2707743c9412d825a356a3cec84313aa1e724c8c423132127c628f859c9323013c4c845358a6a222a4f4c0c50d610e967a683a493c31c240d7483f818a20fa4efc7d51dd52776024819693b73d3c1d2459583ca1652356c52f11a11a16342877d0d5900a60148b8693b310fc363852f0de11dde611877684072c5c59481648307080c5c4415f8306057a3e3c4fd132900a615d85350fc600a21ecc7c705790ece1d983d8939b2e343488572938b1c4c3f187b68d5b1ddc61186ac937f205c496416d9706163c4ea816d05ed26f63558c0102c926ee6008470937303fc27549b59dd6249e780885a92433cbc2d3491f864e23961c0891882cb0c9c0b248c5890a024c10248ad93de1c94335868104f11ee638987b883ab254c49188ad0b4207542cf48a5970614dc3fa82088bbb3ecc7e38fe10bc6059c1e78395021217747ee8fa90b91203e76587608ae72e3459188430ae51fe67028e0d171213f4407476189e213d44a944ed9c0a131c5c4859f095613b22c5cb830b7a162a34dcb210d3508f6472823d0ec10ebe1d78ddc8e8323147ed46e59fa61fe47ea46b996361d02198c3310dc9142e2db81350a15136626c8b828d0727e438d86828b5b21942d686b88c2b04fc39688a487a718541e9433f867e0f4a30bc6150c2d247619f8616879f09f41e743b384fa0eca30fc91d0c3d21be48e8f2890b72474793436b86d62482063c0c712410e9e72883a68f4337a448f434184ae0d023a9cab7124d09de2dd82768e87216c5c1471582aa1e822dcc7150ea500c643785b8805f00bc4eb80310e860a12346c8650d1919f633e8b8693671c944f4868f08ed) (ReplayFast.packedGroup 6 0x279c40242f193820bc236bc28f14c11afe4628b8881b7036c5c146a7859a28ba0b2c165171d19ae4de8b8e8ca30b544c8446f8fca1ee2089cb8f022611ba2a2cb8f0aa2317c2a24087865e021a03fc0c100fd192e3bb877485c30b8436b460f95ea1f4a16dc3bf05b508e611c8f428be3215c5c745cf897e0b5448f40a7827204fc5c78b17014d007e00f801b0389172e01280210389160638f87c3144d15ae55b876a8ac72adc51545618c7e092443e45318ad61602288c9e515f21a9a0cac195171514365268b8e89ef2c8c38644cd859e150a235c46b171513165c7894d0d5511ae5c4848503ba2e2c5c48093068a0d2405980dd00dd06a64b989c90351116e7ed901310450f9e5c683e717ae0f8a208c6411111101616f885c87772e2c049834513d606d210ecb851536147410e435b80d6123a1a3c38306f621e214bc9d713aa0a5c47a4309897e126c3c942399e8a018c35f4233897a0e741bb41ff8b26257a079c71f15f21542054c0f901e1011e0798b8b122a245c48980a9008d0656147834481c32e2457c866681532a4c4f588451fce02a439485bd17061eb4066826f0fc6210c431876b171a228454585410c820eec144882d05220a3c53c40a98e5216f430740798a622e22023c047121a08e40798f2f1286253c48a8c5f122e244c54989eb04ae3f9c394884d1a8a03fc2fe80c700162e0c7a288451eb23c6c5c58e43103e1ed44cc849f0b6e09bc3f387d9170e372c19b82c50cd60d6c38081811c26094c42184f510c620d44d3876b0abe34bc7df81af0872228445f890309b629dc76f8e0f1b6e389c27b830912e21f541e98eeb0c363c0413d885b0c463cec7a8884b07fa02a44f5876b155a2bcc5778a87173615843288078815315441dc84bf034611ac7658e191da6166c4fd87610b4e3c8c2d58f371e9a20bc3eb8fb31f963f1c31e8fe10152053c28c8a7b112a270c26a882d0caa1902054c3f71fb613cc0b383b30212173c7d485c880f3192c15f4047898a24544898fe7121a08e439489eb01e621145c58c5f122e266449f8b8704de060442188630ed62e3437a88bd11422a2c26d823314e2139c546835b00f21044045804703a219040c68403055101e65c58c5f13d606d47f3890d170e1dac37a8b8d10c606045498915122e244c03c8407080a100c2118421050a143444c8a7b112620b4163851d0a420d1c0e8835701c229541f1819d02c6116a03ccb8b18be27ac0da84e71fce24345c3876b0dea2e3443181811526245448b891300f20e0c4e1837b0702224c44c8a7b0a3a148441682c7032a065c1a381d1029206ec0df835701c209e45cc8a5502c612f4054841307c501e65c589eb036a3f9c5c3818111ea22041a4839b0746074454180790fde058c42081ff0dc113165c187e5127d12460a4888288b7052437041ff829207fa1adcb890f860c065c48af90b2e19c43a584c485c724d438b826f0fca1f6a11cc913170a08e45c2866f095108e63948a4a81e7244c39480f3170a292c33784a881e73f9c4868a6f033e1ca448a89130e2e1f945c180f30fb21f9c62f891713d60b8c4e18301138627ac7f387290e2e2e1c0c0826f08721f945c184db0fb21f9c43382e505ce104c16a8a930ed6303c5458ab7155a150415c87ab15de15441ad82c70132157422d894d068a199c11c435b83a2220406b8b8902c61f0c420849f103d0c0648c84bf0aa22bbc54342e393d612447f3819f170e0604394891512261c5c1378a6f08721f945c184db01e61f643f3890d1716317c48b8a9305e21dac4318aad151614441c082d512160cc425e84b7097e1544266844315de22145c4834509c62e6c440882d06020b8c0e8889b06b6147450445118e521c5c43189eb0ed62ab41788a930fb21f9c62f8695151a29ec2c385110b962ab4288858709a6271c4538b9b11261e3c2f285f10ac5172e40f895f0a22161c4e388a71736224c3c785cb0ba2158a11cc82d04711a562db86950a2607da248cfe7033e2e1c0c08729122a244c38b826f14de10e43f28b8309b624345c58917080e10145538403084624644e18a8f121a245c394891512261c5c3f28b831232270c17889eb0fb21f9c5c580cd10c60a1454489d7155a29cc273866b092229ea547c8631516063415481d1058e29ec5398a8d922a244c33584e68923161c28884d281e71ca448a89130e2e1f945c1826f1fce29bc0cf8b87087224345c58c5f122e025c248818109b610440e88047080e1014201842312320aa44e18863151606340458b8914e61f0c07944918e522e142488a4a81e703cc2734a8b858a19f415d849f00d61a520c6cb8703020ae4529805f031a08a2208c0970e522e2c0488b890f86207c079849e808f1ca404b804701162e243e1881f01e6127a023c9eb1fce2e1c21c81810e521c5c13787e51706136c0e887d90fce011c162867d0576127c03588770d29011e5498fe70c82060402389c307020bc4545838113863f9c32084bf082215441548aef14a614840864a8b8e760ee41dd855114a62bbc290810c808f3f9c3208181123212fc208855105522bcc57782b914a6011c290810d150f1dac55687aa89232e143e4866f09212a0e5c58fe7110206d415e828710f2133e25b84ce91032e2c4f581b501bf22041a440d781be035c1f14a7b887e218c49582f48553))) (q (ReplayFast.packedGroup 6 0x1c3229ac8650a691bee4e7850f13391ba6430875e8ce71ba433986ba867f16bc6a243379c86372c1b58e191402286c19f83370df522866e5836b061628f4721833f12e22284526492b8abe24ac19f46fb8df625c2530c2d71175294e07f85fc949b384c70786d8948f27ac1c74a43877213a208ece190a3e1fd2047c11d011e03c251ec00b1c26157a0ebc9f503ad1bee7098e250df528be20f80f0941b1f945064a2b86d638140058e110abd280670c800b0c22157c28f8e051c2111865c387eb08c126c62de82b4898f131c50049a39dbe3b9c31942a5970a07c410e82a5057d0c3e194830e8397004c0e548cb970e09bc0b18a6c913f1f8c49f47ed9712024c24287ec912b279455b886315262a223f6cb8903be1fb2217c2d5085d08be5c4822f04a6051c15e841f1345135e093812b09f606ba015c0b900550ffe1ff84d71fb91f7e44a8893105a1f7a014cb87158a00a2248c4911709216621c85668fe71fcc0844737913e1cda38ac153029e1f8c348885887b32e14149842307b113064d88b8e83430684260451195f2279428882bf188e1c520bcc1791195276643089d8944b09bc32541f18a3a07c2510c701170d081e1038b8894172e1c43c81810fdd282648b8b8e93f70c9c5c549f1890a248e25f83b908f516864a98923103a16821c9c393171527465c583931299230e46181948f9f2e1c03484470f9d27265c789150f09171e09e81350276171c41443039706273c1814595962e16524e3caa50d85133e2c7895e86af2be43c7435186ae0d4443c448d891a09541c184ce8a7b0b5425f8418804b01a429e401d83020094010801d08720742415c5bb10550da65c4825306d126f6049831c8f3b219c16f879c8aaf2e1455285150aad26ee37a843912b506de02681b6835b06b419d49b187720c1a1c9c39311cd269e049811f823e268e02480f0933f2c6c505496b93d61322454c11d115125465c38dc90a122642495ca6712e101065498821008109c61388b8c9017115c60184a48e870604405460788861214303470f8f7e1f345cd44cd899a08e232ac7431e850cbe5c5832f0ca90f061e0870e8c370e1412146198c32186c40e8eea8eef1bcc3bb42ab9c76299c71282ab1c0513ae1da84ea8f8f1cac3e3830b12691f1e39587c712561cac49a492b92a203fc4b58d448c03163c4ea8630884f109c13942b78e5624d2133c8dd11b60adc13386008e4326b4430870889971df426587208e131c2437c884e92430b94173864e8b731f8c2dc88e4917f2ca4490484f887e1c8649587208f9f2e1c0b087ce909b209c521884c8a0f22fc2834519909e237c28c88be80db01b414a48178c820db2327c99f129a193c40b49919ba625922c4cb8310f6162415d49319c8625c23e3c7c703ba390c49847c78f8e390c49644b1973212c45238a3d17190a9628e82a492f31f943db442990da2e1454d84288feb389471d444d95361132309c12b120d146e76f84f512f10c0e5c187f5060510a64d6851d0852146c309454b826a2e243e188e90ade19dc2a5497790d6240224ac70b092910d63e684348077372c5c38b851b6e00ea4a1c3e1128525ce3948550929f110c3a3834484e3198413848038292200c6338a20884b10945c6473d9486291439e45f18be22e3a4a1c7c30afd24860b1822b0ff9240e413873a87e70fcc5c247a58ec23c8a37bc9a3173505e60bc88d482eb2e0c3f2858f02e91ade3e187a48cf70afc35b85870ef1029655c80a48adb1f942c786f6884b1a245c68a4513c615b2183cb8f0936044a153c48d0849056e0ad867a851b0a3415341cd9e860d547a241c7838e21e45cc81cd060d239e5c58093090a06522aaca910f9a26c45798554909b28946188a208fe319e435d43b187622e0a39fcb1d0fe22ad439f477b909a2e3a3a1c9771e8900ee380803a8aff15d42bf4657970a2a9433c877a888b11142f843f38a3a155a1f6cb8313ae163c3a1412182420fb41f98656918b0aec3aa8534917f311c44948bd90da240231ec63d0bb90756773895303aa3bd2453ce03171213f4450ca1b12a106265c3818900be1b2a44dcb8313aa036a414c7e3105122664a683c504e5045e5c185c313a2045a440cb830b1e273c3f285c30a711256381849503890fae5c1853713aa1fd42c783ea84e309c45c648179712380c40b484d93d62132001c543000608e2359c6b3087d215e5608098909b2be42a24099889e1daa041c0830132157236ecaad157a1b7241fc2e70f351e0e3c1809701e9208e173841487370e6c1bd88f48f4b2e242ba87a48ddf237c377480593ea2adc53e47db93ea2adc53e45f1962e17c461e854c83ab254c0ea88e71de51f4e41789211e9d1ee625f82df0eed1e3e5c789bb08ad1e1e0b181610ed908fe11f81248eef0c9c41f4461970e14dc5628460805f01ac01788ca8e7729e444c4453971e139c22944e983021cea1fdc4e907f62e121b5c36b1bba031c3d48db71b6a2f746ef44a1971a2c9c250416d93da05b23bac9f1007501be0378b888e731ca442644ad8dce1ce224cc39f13ae210c256430987720c22180c72d060111462288498862304dc18846b9830e294a28dc51b17091ab60a886ac8a17243435c41398272142a14bc9cb052d0ade15b87868d971b2c5c341cf839e2e320e5c1e1039506ce0d98b868e1b) (q (ReplayFast.packedGroup 6 0x2c8c23c86b2862718943148fbf09bd0536189814c8a373b4c28d8f228fff26b442746758cea2a5c3ff849c8aef143c2bb82ba8437086c4e3491b897e03ca004c7e700112426165898e8c6b14b431a8600916f386428f8a0091572e3c187848512d11cde37888d3108a1cda214c5bb085120de3198f22868720dc46c834290df3b2c76f84f51369215e769851a8baf175c42b448f80d614dc247485f84c20462315c9c30702217c31541c58e061c2c0e243878b5e05541c3403393da00ca1f9c7d507e621ba329cd5b0ca63562432cac112b51c6e38d8a22802b005454f47c19dbe277c3e046339daa3b9c31947db89ea168a2d2c7db0b4920260ac86cc8fe338bc3c68e2c8fb7053c0a8862c8b2b2e3c4f285948f8313d4493477b971e1c7c3bd41c5915607123c1c93d1c8626fa278cecb101e13c443746c19716077c20689d0855719cc15589308abb212c80a86c086970d2c5c1422b952a157204dc6a3013506e621c83b90371089e113822b03591b46242880889bf405426f455d8f821fc20dcc1811521027e04f81b90f061572366c06b0dea1b540d646cb859609da11dc6cb1211001e11d80068d3b01ac0b186cd036119f641c8a8281630604058436790c60d9a2d0c5a11e4518866e98a5e8ae3284450a873a88f32c8c34e4471971a15aa1c3c16912850d9e5c787da84972e344218ab70ae2092c1b342958e361ed20eac72b0f6d055e41687ba8207055c15e40558e261dec02a84bf0f86218c5498102821f02441438a8a82071ebc53f80e58b6e16cc22740959fa63f5433a8a5b0f5501565c586790e0213d479786d11b96002c3108a531ba6297c432855f04de1f0c0358103171e40541938abb03022b3421c867d091e0ee411481ad012a386408e81bd0382147c3f2823914b22e0c6db826d137224f47108a1f07a6288c7ac85cf1d961e7c56782df05ca0b9c3208edf0a82131447684711c06280c49080550a76188c7698e43052a043c2cf8ee703aa0394527886f116e3c9479d847912363cdc55a83cd10963d347df8fd307fa20bc31783870b56169c78d4acf88722e3c13681bf03760ee41938a43123210841bd88a7116e11e2566cb8d0ad50c7e16f831e95772a4c43187c314fe27bc4f6849f0f5d11c65c78327022611c42498481068e2aea081c6790da201ac5358acd163616dc2d98102959b1f0c40f4a6b90c62402081ca6b112a139c0818b8c95973c6c4934015802e00543ca8330958f254c4374893936e236c4494ab588722ad2537c5bb14dd2b0e2de87ae957f2a4c2278a7e957729541b9450b95f2142a136c497074609b23adc9df0eb52ae67a1835d1e892a1e7698a86956b0f6c19d4ab3927a20e2294cb8d0af614a2310cd450c42350a33ccb850cf212a2402c1811009249649285aa950f26f454341038b2e10e4465403f820600fa058c0b117092ac628786e8816319e40584a598cf22962079cb8f13ca03ca288c15102aa05ac288496992d22e3a557c9ad152629ea2edc85f0bb520562118381102929be48686e88a9f274c2a74939877224e242dca6f1f611d6e493875b10b52a0e541802d805a231a555cb891c0a29da453c49709262e623ddc0930f750c2e7218b87170a1c04185893d114e2a0a532cab714c92aa60de805d00e52a8608e8e0514cd24b6769892c8d6f1adc5c44a9f971e25343354a9d8e561c4c3358b88913b227415d44f793aa13da01fc1f1007d1ba64d686e894733b54278463d85aa0e2412143e38fae3f2c31e43df971a0f7c60083e2848712fc121434b8fca0d2a05cc0b914710d5e221835683f7111c034839f03f5176e41085da8d5f1dcc35788cb0ee12a6616a89f888972e140c0842308952a5e7e98a5b1fa92a46211853c951f2e3c2738784951b280c1f9861e8fbb16bc3df87dc95172e2c43c834715130d4c1a447c581921f124a8c3b512a236da4bfc23512fd273e6e489ce950f249c42d83f3903a3b9a1b0cb870fd60d82058cb85154a0fca025c2bd00960124058488d8e5609bc3d643b5876a25943d0888d09d506b60d68b8695072a0c5c44a8590722a0e28f88c694fb2e0c07885af0c76096a53cc59f038a14ea53bc839118e2264539c02d0ed929be41780031e9929b65c18d430f1213ba52fc9650e9e03fa526c53b0e9e166251ec6f508822a121f3cb8d086e0f9a140c2811735288624d81dd13e1286e275853a93b3272c4ec476d9c3214ea3aac7e30ed9198e3aa86629403388450f40ff81fe25943d0888d1371273e5298dd30f4225446db89b8925713e449e8db70a1228846da460d8c1a24aa265c77f09950e8652983a090b73c0c42d486f9e0621ba30fcf030c3d1f56780886e8c331f5430c49bd8faa3bb23cfc79f0c3124b63cf8eec874f38e41d348999c7224b21b5c36b1c2121961b58e1280170dac00540c7818e3842339c0c71c2513f6063800a87f70fec27e459987f6166227cc3fb1c1d0ed61da84f88bfb0ed42fe40ff81fe13e2267c1550ce511162228b8e80cb275c267402f80ca00ba3bac899171d114622887748e5b1cb452f480b937a2e223a1c743170d00960128b868a9704f42a540f381e62e3a1f6c39f07d915ae4f1856a86231cb418846ad829e1ab209cc1370271075e0eb8b8e861f0334187425b84b62e0a00ec01d170d1d7e4058b8e82b707640ad470d90be) (ReplayFast.packedGroup 6 0x1f942b686c30a72179c53d403b97120ee419389f10926125c3358485086e0b7c01d889f0cd500ee5c3818100ba29bc48c803b068e064a02ecb8703020f54594872917122e0c3fe825f117e1f942b6899f0c8a00ec02e81bb04821a741038183087a051c04884fa84e32adc4f1876a84a30e2c4274223874a13744ed421b8ad62e320d8cb8d0ac506860b182c714d1064e130802480bb01745c341659e463cdc30883a507fa169c1f483e2826303340d541299a8a2e0c7028b891a5e215c53b83fb118d01760de805d036100ee16f833902320c7a016cdb704a238145c4802d007501065c28041095219bc25f85990066127a020c943171201043358b8a8083250c5c2851d17122e34254866f17161aac09485bd093e010426a8413095d04a65c684af08522e2c193894317121aac09489b71382270c0b2841312322ca45c689e3043504a64a18b89170a12a43378b8b02ca2ca43e48131043a2e34552851d0c0a180c0f8817b0cc20afc1528129104e088c438886b034215a40c9829a84372e0c4ea8b8d10862e143e48aa50a3a13641a580db0e7a09c410b88b504351c8627887210b3d250e5c284a90cde1f2439485db14911f863378a488e7b28fc52087e10e7924ce2d789788417082c10c820689b316bc3f284d889bf15b426f43fb926613ba126c89f0dda232c49f41c58bfa38140638db5076a299c7068b85074e287c0e2812707f508fe0dd824d047d00fe5c2851d007d24ce3f8893292830aec412868b0c951e663f2893e88532e143e484288df338146da83b51c1a2e141fd83d11712231c3cc8e05171229dc46386f90389216e39487e50f5901360268aa88b331f2440f40ff9c0a351407f8e0d1c422e0c5c48d2f10b6231c44c80050e9a04ac2cc43a79c0a2e2441c83a690b703fc7068d2f1c42231c44c87f110b524261cf89089273031c2af47a99eb21ea2492c7290fc61c5a47bcecb1da60fcc7658ed31dce23da490c39f0a820a1247bc4f512a5159e1e1856691a734bc53643e3876e0f8a0a9ce051a5e13ac29d8152913b218c432487790620d647d883951f8e172427a89248dbf219443b89668c272b0429a86de874f287c53983a682a727740a986129123224444e43a1971e0e8448f489d970e2b04431895a912322445c78b8b064e2e24242889c8a1f210c2878566913b2e3c25f8b87139a1e3c49b8b868a533ea43d4450f8a521a2c2874891833e2e1a22dcfdf08b50c166978b831a8a1b1c18247798e522662359c8310d651d160fe87788d673ea47d886350c4e0d64359467d8cfa20c2363c12b0ca613321accfdf007a0d6233ec633128118de45389f0875f18dc363402d875e00b433e874507f51f6e76f87da8c4f189c31c803d1f7d221e273858d12c5216e0d7859889bb1374266402d805a0eba1b2c2d506c9215e53b88c709de04ac3a645dd8c721772309ce051712167c30984c6875f386471088c7075e29da417c5fd12a1198e7e383cf1fc2198a22dc62708b5137e4ea84de8faf277c3eb481589962e0a2f8cb8f121a27d42f847c58be61f121ffc3ff00151d3e3a783b48ff73f9c2f144ff9fc213fa3f0c7e10ff62e6a1fcc40107f10e5627983948e830fdc26687408f433ea437f44ff89fe0e561ca87a08f4b3b7c2ea8f2f04ba1b6c42583fd1e461e923accf250eb1203627a87d48faf13d450147a59f521692396cecb1e5e3b7c2cc83050b3e007c52784cd11ed16967978fbf1e6e184442588f90c720d6439644a78f4a1d62055c0ab094d13762d285a687f30f3c4c184dc86b33efc5c68fdf1fc23f4c7ea87051f8e0fe442d42a39e362e2c41882a31e863d1403185a706b229e452747678eca1d9c4ae469b8fce1a6a363c5f30d8d1f1633183ce89ef210c27b474f8e9e26423ddc27d079d1ea679187588e5b100439647a184fa0eca3acc5f71e6e18a4308875882fb03fc3a7817c8eb318bc42587588eb716ec558455d8c461b6c314855c8e5b1cb41d946b38be61aca26ec4dd04f91cb62f1827c8ddf3b7c27a861c8a373b2c28d46c7879e3f7c33146b38766198e2f18524842b3d3410a43e99e9a0fa22e4c5c91fb918de3eb86368c6b1f5c7e64627901a18da308cf3d1ea517de79d862689fb13f4308455f89fa157a2f9d0130be514968098524880340542f94395a02a17da13ed0150a49042604b8522801710041b587a91ba613ac3d08e0d0db225c447689271e763d44425880d1f9638844638ed31dce254c7918f371e9a20bc7d88fc71fc213cc084800b0abe185c3cf827b0c4618a431c8167072a09f481f450b878624e2051c0a311390b4e169881489f304f433144cf80261f120b5c16b099d05760ae8b86891b1c64285426d897609b2165c7bb171507ee16581fa827f04fc39643fb84a20fea226c42109190c4609d8310827321dc09c425d8eb61f02128c3b509f104c62268b84800f06ec128825d0262001a312c7e50b5e18d21d0c2d7002905f61d0896482af055c38989ef13da127c3e187ae82af055c549886314fd05760be815d0fdd1756765885689bf1bbc36344cb93aa234a0abc157097e1dea195c86710c224620abc157170625ba0abc77b17160e1406284df0656189416a8867064e2a4c38987c3171617642ea85df099622440ab80f486572464443832b0f0918963e1881e89bf16ec3e1881e88f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3cdc418827f0ad63efa09fc003171e1ca45c185af0fca1eb2067c0030ef6000c1f08b85019e16cc2db8d2f0bfa36dc1da8673170e1c046e584eb127a1b647218971171e2e2c1ea8f1b10de3b2c2af86170f3e09ec31f813f1eb20b6419c85631f7d04fe5c78b1b008e1432067c0cf0ac62e32067c13f019e3b7c7658d2f0bfa0f846db83b50ce6157c5c28b870e02372c275893d0db2185c27a861d0006093216ccb85170e1c046978db7076a372c275893d1c862aaa126c01d170e10e45c78b1b0e521c040c08f2f1eb21dec4f5850d074e011c78d82e304f621bc11c85f70db6212c1fe86b31e6e3c8c2ea8e43155504fe0018b83113614cc5c1858f0fca13644ea8b8f152627245478739027e140453d40cf97160f845c28003171e2e1c4f5844107c61efc3e687c317120b640348b1b019e09345c742d980062e3c5c1885a819f2e3c39482df073e0a1406780cd13d6214c16c8545112e248457788f105ba002443184e305210f8e16f8003171e0f8c1cf82850e522b0a1f1cb830fca1ec21f0c00307b72e3c58d8729154a1f2428e82f113d6218c3f480090f2e15444498aad0fb2211a1d8cb8f0e520ad219ccf1b1f520ce21a3c7c90fc212a219cc5d51e463cbc182432198ce151a16ec32505b90c1679b8193035618a442588f90c720d643e2427f93060eba124c14f02d21392070c511171619dc5c6832710fa288413f8249183215f2005c30510ed000e005865701c2067c00141b18a9615820d4c5db0a6a22cc27385b5118903860708563171903860d483470006002c0d883b9093612fc38f8b8b0f2603820d8c00b00062e2c1a38a9310c60ce419041a9800606a444a8b8c8353000c0058347036206a2190c7c3170626942d7831f120506a638f8b8b06722e0c19081a886730c9c19c8b87087209b41c5ca6f0e3e1f0c2ed881f0b7a127c38b839b0b2e0c040b1844d14150d1e0018863120106a658d88630c1e1c7c1c387e50c4a137c15f899f03521b7219cc47d0926248a125cb8d13ea092a18fc8d9087e0f842bf43078e2612fc08e88ad13da262a164c71b0eb50a963e185b714e201543d840038016000c25f8713023a27bc4f6898a853727bc53f411d9526218c53f411396461a443f1867a8007002c0018713126901e6797855c800715ac00581b11e362e1c33c87011526218c69785fd1b961d3c339855f17160c9c7d4829b0f8613d476f8ecb171a3efc1dc843909821c4c1ab866b0f1e044c7978e19023a01e4701847d0902125c28f86670c2e2abc706884f087e18747ac88b71c42303c39d827b10de1b0c41381930ca618944d286291a8a007427780030a761b6c4cd884b0baa23e479186271e6e20c41ac8fb1072a3f1c7ed8fd3079a282c561839a853706c47f384f51dbe002c7658d2f0bfa3ea45c5889d095e19e41938b871b962e34380874f0cd60d5c3398e030abe383453386170c3a3c6c13d8e4312e221bc0c98e431c062a4c4318d2f0e261adc333896f155e10fc6a28f590e7618a42d288271e4606bc2ea84ef150906c60d88b8b097e002c38983d50f861eba12fc649060d06c6005825f001606c433c425f970e07de0198a930f8607dc2db8a7110e2256c36787b083ef1f0c47488fb0f6a235c2d989ef10821b244aa41b180161c4c2378b8300d2059654987c30f5e1ed42db85b3157e113c435853f147a210436988ca81ff20c44c1863908020f3c13e85e31f520d62005c00b171501064388a7e80172e242428a930016010425f80ff11221c040b2800b097e2a4c26485ad13da25b20b2c4c91a8a2e0c27a8edf1a5e17f470289391d96390c48e861d018e224444e8dcb0e9e299c4b888ed140638342578fbf171a218c7f38a9317120f0c4f589ed13de1cbc24f8f2f1c3216647108db7025223dc0a985d50326293c79281ab036204d42898a711352207c44981f71e362af455687bf0f9a17ac16486551ab605920d8c9ef09ea3b2c3ad8f591e36212c10385a707fa260c2ee85ab1e863d14182897b05f2204a07fc00b097e2e24242804103620f0c4f5847304be0a6c4f689ef093e12fc54980ff1b9624d4414872714e21b544d440ff8e0234bc2fe8e0512723b2c721891d018e27b44f7849f13c62e3424d85991b6e0ed453389710f3e386407f8ed3137a2a346a28b831e5e3efc4f584bf1fce2a4c0a9880f09e2218c54088af11921cec5388a070eb63c6c7d48fd50f510a6e44e8b8684bf06c44f685ad12d909064bf8b88840f16a43e941b1801612fc54984c88357138430841939e5e17da005cb8b0362002c24d8b890cd60c9c4f88a9312d501765c48183069228cc1a2400b97162e240d8866b00162a4c4b5403b80d60ec2005cb89036219ac3948327152627c4594886300ba01040d88891030210e45c483c10cd629bc0cf832713e2124c24b8b29089a1ca42428a9300160b943208541011606ac1cd81830b2602bc43c8a0b0452058c080877111ea1e343c889c314f5002e5c48041036200ec4488e430cd6067c00e8e191c0a34bc2fe8dcb0e9e38347108a6f1eb2060421c87010bb6218c27a8edf0e520c9c4f88f1b1e5e124c24b844d15263b2c5218919083a3ea44e1837b025a146438486371416231c130816307b622fc2ea84db1f7e351479182391e6e1d040058db71146292a02ecb8309b216bc2c789d50c4a) (q (ReplayFast.packedGroup 6 0x141a096ca4f0b523b7c2fe874f018e299c49889bd0e422e2c0d5844904da0e5c6a285631f7e24e430b879f151a064c4fd851914de13d400e81810772113452182e31f5209cc797841d04720fdc1e48493044604b41db82150c5e23e47d985cd09fd02be4368a93135a261434a8abe803329bc5c7400b800624dc0058019095e2e32031cb850422043200cc00b15263f9c69785fd1c0a24e47658e43123a2e1c6e5874f000602bc0638a6712621e7c5c481dd1c323d6439584af10c63efc01f8a6b053604345c28db70f8e1c042758ed30a7626f454680631d963b4c5c58327095e3efc4318a931fce07840ef8f590de6040c4a687a70a8228ec00c89c31e361c2428c8a870b3e0fdc7d48f2f094d018e2ea880d03263c6c79181ab10960ff47978f3701fe3d0c7a28063130225ec17c86e5102618bc15183f88207111c16d82ad105a040a086c033149500fe5c185af007d036619388630de6111c13b8227007f2a4c5c182170fca163c4ea87dd12f22c8458988ff0f9a1794280810c8017002c5c6827080172e2c0058ab710c628a2005cfbf1e362e1c5c48003015e12fc0f8872b03ba2f8c1dc83270e6a090434c8919007e2e147d48f5910c62a4c4e187091c8638143808e191b9634bc6db84eb0a76167c52785fd0e9e383471088c70baa3c942d482071d96031c53389311dbe23b440681ab10963ec431a8359127224743cf84f51406064c314862701b23f1c0058b871712000c05784bf03e21cac0ee8be307720c9c39a82410d32246401f8b851f523d647218e191c0a34bc2fe8dcb0e9e383471088631526270c38488c70baa1c046db84eb0a76167c5278f25040e3ec406c8d45003a060428c843909ea3b7c76585db02ce127c17188ad1e5e133426b83fe82cf07c40018b89015e077400485db01aa2e1c25f872b17c60ee4193873504821a6448c803f170a3ea47ac8e431c32381469785fd1b961d3c7068e2110c62a4c4e18709118e17543808db709d614ec2cf8a4f1e4a081c7d88fc70b523b2c0638a6712623b7c476880d0356212c31a8359127224743cf84f51406064c314862701b2351428c881b031e1c144568fdb0bea13cc023816710020ecc57787f3021a144c15d858d0a4617846ad872c831f07c45c38b89000602bc25f872b03ba2f8c1dc83270e6a090434c8919007e2e147d48f591d9634bc2fe8dcb0e9e381476f8e4309ea38647068e2110c62a4c4e18709118e17543808db709d614ec2cf8a4f1e4a081c7d880d91a8a007428c854309ae3cbc1ff400b872a3cbc00585c881b32e1c0c08863064e12fc48c89c30a320e0c1bd843904da0ee43f2858f0ada1e1c17a87ef14160b1c24986470ac6036201fc9c310c60c9c5c38439077212fc5c480030d3207840ef872b0f921aa4315882d007e06045218191031e1ae445d87ef0512058c1eb8775044a292201fc863152600fc108849e84832e0c2d7821683e302bc5c480030d3207740ef824103432e2c5c6884316462e1c22084bf064e0f54126839f124223c41e2828d03420e7c47887c9154a07c413f41a1970a060454989e304fe0684376427f884a29ea126cb8d1646000c3958216848302bc5c48003170e1a640ee81df17c61cac5c588630772110425f832707aa1cd410b8227873e248447882db055a28b4148421790c62a4c5c184d90fca163c4ea89790ada140442740af971e227c10b8891044e3c6c7028d2f0bfa372c3a78e0d1c861c041ed8db709d62aac0638a6712e221bc27a8edf12723b2c48e861d11da280c2b18fbf015d089e5c785db00061cac1134217971e227c10b85631719085e5c3844700061cac120821700d227245c785db13d62a4c43181bf0a8a1c5c46488af119629c439d8a190dc1085e5c38b8f16361cac5c182170b5e1f942c789d50302226c1f886a5116222e42b689a5104e2a4c39d4241971e176c113c3471709085e5358b8e807b2e3c190854c804b212c01e4003804a000c5c78a9312d500f61fe8fa9007908465c2866f09510096012800314de2e3a0dfc9eb0ed504fe18f84ca820728b439d40d595e62a8c21a403d9f6218d41d78627007a17cc7df8662819f1e645c74025804a000c0cf8b8e804b000c3bd80031e3600941f08b85170e1c046978db7076a372c275893d1c862aac76585fd0ce61b644b8886f0abe185c3cf827b015e158c7df40af971e1e140238f5906710096001877b07c22e140678bf3097a12dc0018b8f16361e1448b8025171a27943948b8b171206d47ac8b871b96390c7de80af01aa386478d8ecb1a5e17f46db83b50ce61c04275893d0db225c45558a871da6157c30b879f04f6011c79781031a8a054c4078f231f520c12081c7290b5e1f943d640d5970e01a41cf8441171606043fc826304820a0c1138743020606ec0df8163042203541a88217069a0dec25840af9d9634bc2fe8db7076a19cc2af8b850e0213ac49e86d90c2e25c43cf8003171e1e1478d827b1e5e2aac5438ed3008e2e0c6a1878909da203c7918fa90609009606783e11b6e2e1425b84bd1eb204fc5c381810f9e386400e8ecb1a5e17f41da86730abe1c046e584eb127a1b6430b8e4312e21e7c0018b8f0f0a3c6c13d8f2f15562a1c2fb8ed30882011c39482f105c608e405787990e2e1b6c0128d450fb21f9c42581bb02a619d41fe880f1e46) (ReplayFast.packedGroup 6 0x11c401a8b87030200dc00589e31526213403c806b00aa08ea03cc86300f22e0c5c38181087200d40b087ef012e2e3c25f800b064e000c1dc80b703ba1a7c04a8ace812f225401b407980ae00dc421800b0f8616bc09f4037806e010629a8ac102ce16cc04c4037801619e45c58041170e1c0403c8fe700ae13d476f8003006a00dc7218ecb1a5e17f40ee8e031272247430e8dcb0e9e031c533893111da280c4318fbf00161cac7d48a931e3621bc0c982a505360b240868f591b6e1f1c31485d51e4606ac42588f90072189c1038103149e3f7c7e98fd514ba06bc263896f1a89025600587c300061cac2dd8249155d010601b832700f200d45c38b8d02c2000c236846900161f0c01a806303ba015c431872b152602dc4f585db0ea20a6c020849f05761b34273860b0ade1c7443489590e6d01e6001800b0f8600d401b8b8700c62e340b08be500ae218c34f8679170e073c4228b8d08720ee425f818114862a9c5c583270676295c03582c7087e036440a406384de098c1de81d4806f1dec0054035971606c40058037006a0c1a02fc3fd007100d60058003036200dc15b8b8700f2015402b84f51dbe0cdc30e8ecb1a5e17f428f8dcb0e9e0aac4768a03006a0a941648f59141a351422a846910c63f9c1938e190f861cac03184af15261c047df829b1e3604344378db70f8e064c2ea8f230356212c1fe8039040e293c02f8d5b1ab206bc32688d9012e1bc203cc00b0f860a54472803513da047201bc00b006a00dc3e186130b66271201bc00b006e19e202fce430b3500de5c3870100ae13d4765800b0a3e34bc2fe8e1909fa372c3a786731542185c00181b105561e7c76f88ed140600d44318fe70f861cac7d484af15262e347df89011e3621bc0c98079077e02543be87050cee00dc7ac86290c5e040c7ef88f9109606ac79185d50f8e1e0c327851d11a605fc02f86bb038208845128228812b00d45c3870100f20f0c50981b10006116400583270f86025c001800b00ae06c401a80951eb2218c5c38701095e13d4765851f1a5e17f470c84fd1b961d3c3398aa10c2e0aac3cf8edf11da280c78d886f032624047f3814f02d20e1c2a181af1a8a13bc3c187a4812f2a4c431872b087e213c39d89c3138226dc41686dd068a025c0f980f4812b0cb4057407980ae13d4765800b0a3e34bc2fe8e1909fa2e1c6e5874f0ce62a8430b800303620aac3cf8edf11da280c01a88631e3621bc0c98901095e3efc7d48fe70e5602543be8705006e3d64314862f02063f7c47c884b03563c8c2ea87c70f06147411588d30442192c3f28d4509de1b1c03c409580ae13d4765800b0a3e34bc2fe8e1909fa2e1c6e5874f0ce62a8430b800303620aac3cf8edf11da280c01a88631e3621bc0c98901095e2a4c7d48fe701621f943ec87e700aa351453882c91eb2044c21f884f0de2270404a8aad0caa0c4a058c00b006a2a4c02b8863120212bc5c68fa909ea3b2c28f8d2f0bfa386427e8b871b961d3c3398aa10c2e000c0d882ab0f3e3b7c4768a031fce0c9c39580b1087e2abc427873b1eb2303c78d88270d8621bc0d786250326351431484ef0f06175479185a48227002c02b8863120212bc0018d2f0bfa06c428f8b871b961d3c1558fe7029e05a42a181af09de1e0c3d24037865a02ba01ac8630016015c0d884bf006a00dc2ac87e300061cac23c88430a4e25243428ac50d5a0d0c089403783622e341dc84bf006a1f8c005832700061cac0d480b10fc61a1425f8a93006e2622058c6b70efe161c213403583e2002c00181b108e219e40c685bb064e16f42d78b83073616dc2d98b870f8602c44318a930e56113c01a8b87087209b41dc869904e60494274849310bd00d609680370efa22b407a849f0ba2174c41d803509f100de2d78b83064e1f0c395843f109e036439d89c30ba620b4410849f058a19c4320841b006d06363e1872b0f5d036606c8250824b2e1c21c84db04da0ee40fa81ed03d607cc0ef81e10d3209cc22684e9092610740c682a903a22a2c09288a706f62a220f8c895170e2e3421c8003036211b4231832700161cac32b85db15f207c42d785b30b6e127c5c1863f0ce209b443e8671170e2e3421c82790716058c1fa83e483e3002c3e1881e83631dec00541a1897e07da0ccc9e3077202dc43e41918cee14d43e18af90361063e334819882cb1a245918a45156e278c391412d8aea1e8a00ccb871b96006206cc8610ffd01a62478b8c80af015c005806903ed01ee13183bd0cbd01a6005867900ae002c5c38003141a2e0c034872b02c9015e02b86790015015e00587c3025a2e2c001872b097e0f543db826f031e015c3958a2280af059c5c3805700d201ec3a140578006002c25f87c30e560f543db826f170e01a43a18b8700061cac25f839f05be0a1402b821f034212fc06c418f801628345c1416780161f0c001872b0fc61eda096c77b001500e64c186390072040e20085e30f7500fe55587010df100e63d08fe080331c0450d400b800624dc10d800b003216ec5c480030dd2243c0578699097e002c78d8ecb000610a400c8b8903ba20ac3e38ed31c0a2e1c3808e191b9634bc6db84eb0a76390c4368a93135a1c242cf87611e461cac01f85bb0dd2243c09681e103be2a4c3798069020625342a087a7058200e404c8521115e))) (q (ReplayFast.packedGroup 6 0x23a44c540399dbe390c69785fd170e372c3a78673170a1c046db84eb127a1b644b888a10c3209ec0c98e190032167c76a89a31e4606ac79b884b07fa00e407f820700171b1c0054037804a00dc25f8046806f00dc5c28025097e02c201bcb8d17122e2c5c380031216009425f83c100ae048c15c82c3006d015e01284bf0162015c01283c3097e2a4c26440579a5e17f470280c7170e372c3a78a67004a390c4b8860d0dde3b7c7068b8d17122e2c001890b115638647108f2f097e3f9c1c083270e020f042428fbf1b6e006444c80351e361f040c980570e5607844a68795051e0aa40ca807503d238b42cf87170c6609bc3f287d91e46351479b81ab00623d6442583fd007203fc10386c70fb5015e6db802517162e242428327094a2e3469785fd1c0a031c5c38dcb0e9e299c72189710c1a1bbc7068003121622ac70c8e210032226401a8701097e3cbc76f8f1b0f820f0402f8a93000600945c58b89090a2e345c383c1064e0e0448588ab1b961c0425f8f2f1c0a34bc2fe874f1c1a38647108e430032226476f85bb015e3c6c26489ed0132015c6a28f3702a620da02bcfbf004a372c5c384bf171a2e245c58003121622ac7978e051a5e17f43a78e0d1c32388472180191132031c53389710c1a1bbc01a8f1b0b76207c3df80630f9a261455686551fce1f0436d8193074a0ff42648875137612ec25a844f027202dc5c38fd307ee19d41e6805900ad02de31781031fbe3ea447c405f9eb202dc5c58193171a2e244558e19004a390c25f8fe7064e3efc00189ed00be0b0c09a8795057225b432d8d450796054c7e986330a51017e4f689ef093e207c3e687bf00c6390c7f38099055e35144ad8153155a18cc32a8f230db63cdc425883100bd02de54984c881631664072838e806338145c38d2f0bfa372c3a78e0d1c32388472180191132031c53389711e361f045c580031dbe167c3198f2303563cdc30686ef006a064c0318fe70e022e345c48025078212147df85bb10ea261440f80af155a1f3432a83a507fa00e41f485a70fb604ac55f803110120af2057c2c30b1a243c39382b90212065204cc9d50fca163c2d7896d0f6204dc29982f70bca18c202bc2610359011e43288730dbd00de431895b157e2324445402f971e2bbc5878548804b2e2c5c78a6b171e067c3bd805711223b7c00182d51a5e17f470280c717122e346e5874f14ce383404c80af1a8a390c30689710dde00940b08189061e214c01780b1004900be5c28db708961c0400e815f0cfe13ac41c8129047210541458f2f006a277c3118037024e131c76a863307e61b6c3c288551eb22e3c0238f1b005d02c65c787290f0a244c4ca87630e2d009602b877b112234bc2fe8dcb0e9e38140638e430c1a299c4b886ef015e351404c8edf00062e245c68b8f1c321e1442a80471eb23c6c13d80b100ae3b7c3bd8891013202bc6a28e431c322e3c3c2804710aa3d6400182d50702245c48c8f1b097a12dc48983b111e61ca44d8839b132a1c5c797849f0cde1d2c7178d2f0bfa372c3a78e05018e183453389710dde09ec7068e21118e09740c98d2f0bfa1dec70280c71b961d3c53389711c1a3884463825d02c62e3421c8a95082e091c3f780f9038e356455c84ef149a1b6c2cf867d004902c65c28db708960b64380801d04ba054c11c81930c663c8c0d5802510623cbc79b40af8b5e2e3c39487e50f5902665c185af17062e3c39487e50f59025e2ed88ee80af015c3bc8b8e80af2e3c394800305aa2e3c02b8b85012e16bc15a409797060e7c3c289b11031015e3bd8b8f00060b545c389eb0a8a110c5c4844d171a10dc02b83811636215444b8233019e2e0c4848a3b03f626c40ae810f006d02565c4808b03b6017203dc6cb000501e6198830f0f2900fe7028b871a5e17f46e5874f1c1a350c469803e80af0a3c16e404182fa20ba01bcb85170e007422582bc806b3b7c3eb402f9e4624bc012400b9c32147c2d14003800600bc02084bf095d000e020803700161f0c5c780030a6a063c46784e70b661112001c00b0082000c395803700f600d2020c02f001601040d08003005e34bc2fe8041097e11a47df8b871b961d3c02b406393a61a6a020c77b001500be01784af008100be0208035000601e40ee8037001600bc562884302aa0544343850b0a6a2e2c33b8a45064e066405b85650a961992017cb870006002c01a803700f201040f281dd0f861cac0318b87043a060455b8863108605540a88097171610240e9850b005e1e2a020c003006a01e4697803700161f0c7df8095013202bc0208db7076a015a057c079171a0ee4001800b006a00dc0ee872b012f1f0c5c58a93064e02dc2a580970cd902660ee872b032102567df8003006a01e469785fd006e002c5c38dcb0e9e0264001803500f200dc005809514d5026604c805780061cac0058057006a288c7ac8fe709ea3b7c7218ecb1a5e17f40ee8e031272247430e80370fe20aac4768a031f521c1478d886f032618a431781031fbe23e442581ab1e4617543e388ad021902665c683b903ba1f0c3958b8b15260c9c05b854b0cda025e22785b70f5d025639589eb15f2038203dcb87171e0d9c58b87c310c61a0c10e824b08a6201403d835b14e101e63bd800a8083147454d816a806f01045c580370cf2002a01bc037095e) (q (ReplayFast.packedGroup 6 0x2e2c048835f069102d65c38ac5170614dc3f5811706c102be5648b210a9d02965c78b1b0a19028e5c78b1b12e5027e0ab8002813327940da4095818a22a203dc7af155a1f2a015c0b5005501965c58385059501360e4804c80c303a407e806080ab056c216402d8ad60022001cb8b001201545c78b17005a16f403d80410006165448d840e80ab00b42de807b0082000c25f8364805b00b45c7871f0f861eba016cb8b008201ec03280030b9e00b4020800300f60b5419384bf070202fc2e7871300aa036a03dc5bb00f61f0c4e2407b801201ec2f840558f8601543db407b80f62e1c0208003037211c203dcb85012a01ec0044095970a2e1c032800914ca015447140659716027c02080950132000c1938064813f02540018041170e19e40dc84708133026443f80088133025402084bf008202645c38003012a0b342118a4308e102665c285bb0b3102565c780950b022e0a04acb8b171e1c7c3e18009162e000c4fa85f1112e2b0c484408384ba2074493407b84ea029409a813d0b8a28c2032c1a30b9e162a030c0e31731014e1588064809b070c15e404795662a0c3b68898801706ac0054041895e0022016c009170616bc5c1846100a5009651c85a0802b23b43838ac71e3624ec01c81ab0129002e78d893a8013002c00480148017002c5c380091149002e001800b005a2e3401283b9015e00245c186a7170a027c5c540399e5e011a016cb8d171602bc0048b83013e0024452800300162e2c5c68025001202bc09180cd0eae0e745c18a0d17122e1403d85af13ae0d2c2c78a9f00c20fb431d80b71c8634bc2fe87891a8601043398e050c1a299c4b88db707a200b430c866b0fca16143b781dd1c323cbc7ac831b1f7e2e1c6e580a30e02013402f80831f5200e45638098819b2e0c5068b890cd61cac1cb40958c52025204cc629013102563178094815f02bc25f8024816f073455c84cd063206da057c009170616bc005889b119222e44ad404d9c5a241c11e804c81472e1c6e5870109d9002e00488a5004a2e2c00584bf00062e340048b83170e06e45c2809f8fca16bc3e48a9d0f6d002e00488a50015026631786db012b016442583b311f201c413e408388a2131c76a837c80f70e4412a82a680f300342674075939e294c31040719fbe1fea02fced5137901667f3840080af280c2fb40478c3e17da01fc27b0bed00e65018622806f02545c5402d805a2e1201ac825014500c626c8b828017002c00480158f322e0a005c009170628340048b830f12002c721803e8017002400a8d2f0bfa350c5c18789008219cc6e584ef12561b6400589310069002e0058f591a5e17f40048d4317061e2402086731b9613bc49586d9170e3f9c76f80b11c862e146db862512e21c044ef84ed0c6620340c98f1b00122e0c26c876f1f7e3c8c0d5884b07fa18bc0818fdf1f5223e200acd2f0bfa350c5c18789008219cc6e584ef12561b645c3855f0062189426c8015171100c61e986ee803318343774015874e007c38089070389002e0048b830b6221d444d88810a6616c440f83970bd61c9437d40098012000c0128b8b0b9e02c40188009170a002c44f8b870f861c6458d8003004a00645c5891f05ae0b444338327171a27ac0a58913149224fc4dd8ac3058a165c180837f002a232c4a68101026100c600580090006009400c8b8b171a224448f82d705a22e244a684851636219c1c083270b9e1ca45238b85078200c400a854100f2022c098832f06fe060c2c9810101ee0a4c17682e90c8e01cc12289bb0d5d0026004848d0015002600589eb112221d40128b8d000620ac2dd85550e522e1440d890d006e00244e581b9133a1a8437b403795de2c3c576403180e22e2200cc025001612fc53540158f2a247a005c00b00622e2c012800313ee16e42e7813d0c25002e5c580310f8600dc389800b00f61eba005cb8b004a000c02b80310a3e3b7c0018b8b070200941938d2f0bfa2e1c6e5874f0ce6390c01b8b8d0e0206e44858fe7016236dc45084eb127a1b644b886ef00161f1c4ef8035008e3d6400a89191c06078c70c80190b3e3b5431983f30072064c0d5884b07fa3ea42d24057970a20ac2e780b0808f1c4c51140399e463c6a005c031004a2e1c5c68003037202c47218d2f0bfa372c3a786730e0236dc275893d0db225c47f3890b141a3514389851f1dbe2e2c19380371f7e19ac1ab8e030d6e199c185862d13be00e45c58025171a00dc1938fa91c8634bc2fe8b871b961d3c3398701000606e40588db709d624f436c897100622284377866b061600d435b83570e26199c3168e031fce28346a2851f1dbe1f0c7df80cd01061b9400587131445002e7ac8f2f00ae34bc2fe8b871b961d3c339870109d624f436c897113be386400c859f1daa18cc1f980470016157201cc25f1c320064797859f1daa18cc1f980591eb200e478d405980621c4c51140578936027a018cb8b004a0c9c0018b8d004a00dc5c48b8b090a1e3c1d085bb126e2e1c39582b5170a00c4091890b129900c65c58b8d000600dc5c483a10b760094242878f0e56077440d82b51b6e2e1449b8b8703c2077c1c081b90f2a242c54f8649111a0e5c147819505523cbc6a2807503d238b401840478faa1d6201bc025008e068401b4047970e009401b84bf1526218c15280330536) (ReplayFast.packedGroup 6 0xdbc06581d3024d000e016812500062e0c0d784f6800712fc016809f1712011400140bd805a030c5c18125013e2e2405e8327171502f601680c5058212fc5c580650d8a02f4209816a80072a640d88002810f00b425f8a99018a2e2c032838501261214009814b0d8a23ac04380bd00960d241d18199053203a425084a30539030e04f8b89058203842e08533005a049406140e1835e13da061c4bf005a226c5c580c511d6004c444810708221a64191401380260c9c24284bf03be054200bc1010b6604cc5c740118022005c07040a9818602a20b4c2cb02d106fe0df8b8e8207040c5c240ff81fe00b20e0c4bf124a2e3a0dec777005906e6101843a82b712fc2618b8e815f1f9c05740db82b6036c5c74099890a02645c74003800600b209ac1350059043e259810e82270b9c0894117822e2e3a094c7b900590196032802c814f04a405340718a5e1c5202cc8f9005718bc02c807100560f3a0dbc325075506c60ef842c835f0cd450441ad9b96027c51541a99b96027c702836a80571494015827c800700ac00140b5805602d202ac02b00a9049e0158126824b00ac09241a396362e3a02cc02b00b100560158014812f025c5c741a18f322e3a0cfc02b0741066e4b58b8e833300ac54f41958bb62e3a0c9c89f171d06465238b8e831f200c5c7418d92ee2e3a0c2c8bd171d060e4a78b8e82fb00ac3c7417592522e3a0b7c8fd171d05ae01584c482d30eec5c7416786222e3a0aec753171d056e3a38b8e82b324045c74155833e2e3a0a9c615171d05460158850829f11fc5c7414b8056164209fc781171d04f6015827282730bbc5c74137844a2e3a082c105171d04c62738b8e825b134c5c7412b92262e3a094c9fd171d040648a8b8e81ef2c545c740f18e662e3a076c9e5171d03964f58b8e81c72bcc5c740df93e62e3a055c731171d028625080ab014102d65c784bf09ee2e2c19a86ab001e074a001cb8f00060c9c5c5400380062e1c04f8b8f097e04940068b8905aa0e241b780cb03a6049a001cb8f097e02d40018b890d562e2a05ac0df171e0ee45c68ac5078a0f1c35183c3097e0b541c48b2908be261c31e8379004616ec09289d7170a122405a84990a5e143a06fcb8f097e037c1938b8a81bf2e3c22b80031712039206ccb830b0604b43b9402b805629aa04dc09b05710206461804f010102ce0598a0481032044517407780862532015c02b171501365c187e50576162417d852d0df900ae016809f1712024c24281290e5200ac5c18b1b097e01340408129005601da040c6b5070a0c9c16f85bd06920db42b689d511360d2c460805280ef1ca458d890d02550136026802b17061f9439487ac80e72e0c2c181e70ee5013604f8b89012612140158b83097e16f444a85c306ca22245c682e50d320ee41c2832700ca11ec1a4804b06e6125c07183a9075a0a8414c404b81b20d22015c0df027212fc01680c51716176c04f8b8911121a641728327001e0e14049848516360d240158091010201dc23a82c504ae05242ab8887057500ae06f8b850bb61ca401582c50f92127c3d7402b82722e2c193802d070a04dc04f8b89012612141a2834901ba20b406f8b85097e03141b288890d320a5c1958b1b082204c42c98895171a10e40158137013e2e24016813917160314444832707360e1425f836501be2e142088699026226bc07b81010096093c12c8093090a0d141a480dd105a0cac31b804d0e5203b403988e10dce177c15a402b857a0b3c0ac802b08660ac41ef884512bd012e1938385013e2e240498485068a0d2406e869905ca031410080b3009603c206fc139013e2e2401680c51716222434c82e5097e0c9c00783850126121412987ed023e02cc04082bd01bd04e6011882b170904ae5c185c3025504de0cf8b86826b03240e54129825222545c6400f801e0044173861a82671ccc2984087810e1042001c157000504b60fc825a8253027c5c4830917150036016800d002603242174127971e2e2c36086aa824b2e2c092809f17122e3c0328127171a0e1441683b9097e008c5c28439153619ac0f0812909a104ae5c1856d02e904a604f8b8900ca239c17f81870a79049e0118a35170904965c783271715048e2818b8e823b121419387348153061402180a902dd008e08e8b8f0046067c5c3411d823a008c5c385c70bad04760168a6f02ae2e2425f8023170e1cac4e6866b1715045e3948b1b0ea9044e0c280cb02dd03fe0628b8904a62e2c07f8385134d043e2108482821b18ec0784109837a027c5c48253083a046413282370265040e04f8b8904a606041b8884881ff2e2c1c2846a810b0e14065804304a6024c5074023805a008c4cb808514de008c0168993131a244404f8b8917162e3c1c2809300ca12141a480dd105a03fc1c2809f1712094c0628093023e2e3c25f8181087219ac549872b128a266404781d081ff158c5c64085910217b440f406f870a027c5c48253018a024c08f89450a2e023c28e8647128e0af2011c5bb0dd1006e00d8021004601ba02ac09f1712094c5c784bf010a21440e98054810b2e3c5c480850666032403e820504261d7a052cb8f13d6029207ac5ff103d02de5c28879016d03962428b8a81c32e2c206839281b7221406e894e81b3037416540cf95de2e3a066c90d171d02de08c819a8123)))) (q (q (ReplayFast.packedGroup 6 0x2e14323810280272e0c43d86b0801f16f44f44003971600340168003024a2e1c0078003005a055c5c4802510c2024c2428125170e008c5c284bf064e0e1409480130006008c51a8b8480272e3451083b902fa0474395869906c61f8c21589ff0a3a1bac4ec843f14c61f7a007cb830a6e16ec1814003897e0c9c016800f0006027c5c480868007009c5c18327097e00b40078385090a024c009814b165200ac25f8327005a003c0a58b2900062e1c01481dd0f3a01ca014cb87158a118434882fb0052000441e816b0332159a015cb8d144205f439581e10d321f94215856d102e10442de834b01b20afc41a8066804f2e2404f4025804a2e3400189cd170d009625f8485064e05f4012872b170e1f8c01385bb0f59009e16a802d0b9e22242de86b0804b0c9c016800d024a12fc1dc800f024d0086562807080333cbc00c400b958e002a00cc0571595005619f89b8801b00340588b8480231f8c4a0400d90c6013404f800d17062e2c549829b064e2e240328011000221ec3f288ff008217bc2f486d6802300345c1804d171601041c2809f1712024c12987ed0d4616bc1938065105a2a4c3f28011001a2e0c02087e50b5e17bc47f4011928a043447f400d801a01345c58327113a2e1c04f8b8900ca20b42428041070a024c1a4804504a62a4c062811f01661cac25780151a8a00640268b8b113a2e1c020809f064e2e240328385095e00546a28093008a094c2428349018a047c059872b001a2a4c14d882d0002004443d806f0bfe25e200cc94d0086298449985ff00dd00560268b8b064e227404f800d15260a6c5c48065105a01040228b8d002a24144f68385170e027c5c48253018a024c08f89bb03a2023c4a2849f01e900560268e43008222745c3809f171201145c5838504a60314049811f0e9a381419380ff1c32372c03a8487118e0054242834901661174232800d00ca1c046db89b90a76167c00c804d1c862e2c193889d170e027c07f8e19035201045c48045070a094c0628093023e1d343fa89711e36017c0418fbf171a06b41e98619002a12ec25a8065105a12141a487ed1f522a4c010808f047e0d4c0408945093a3b2c4d68f590049006632382bd0172051c013819d017601da006c04d17160054549829b097612d4193889d170e027c5c4848500820e140498349008a01941298a7f100e2a0401983c3171a1bd400c80c5001a047c3d380b301761cac22e8027025e0f740568121034a069c03682bc80332a4c14d8a7f00662e0c097872702d900560268b8b064e22745c3809f17120194416848500820e140498349008a094c3f68e050352372c7d48a931c863c6c01c8b831a8a218c06280ff001a047c52980751c3206f43a680b30556121c76f8019118e13d425787c1171a3efc797803f002a01540bf86c11d961cec38388df1276002c1fb84cd005501565c58b87013e0e14193800d1712024c0228253090a0d24062811f016601944168055105a027c3f68795135a01ba02ac79b0d821354037401589ea2a4c7ac819f1d961cec50e8014807316bc01c404b8bda180201cc7e5009a2e2c193809f171212142578b8d02fa1cac3d640259e36009451c81ab0072212c025404d90c60562025c3c900b101165c58093090a0c9c1c2804a80570f2479b897d005500d65c28253028a1fda017c04501ca033401780f1015621d44e5899d135626842bb81bf031a2ab455e802317362e143de8515006a1ec2022c875139603344ce80e5005e00f407b89a1008a008c0c24045970a01ec32e4035970a05d40728579155a2af40178280801b2e240f0807f0182022c242804b045d000e04f8b89005a04940018b85001a20fc5c58327010d00360018b85005a049404f8b891706003417282e70d3203845c5802d013e2e2412984bf070a12140098199008a04d435f814b00aa016c35180eb06e603f4050400d9706027c5c48003170a00d40c0802d024a12fc070800d009a042c0888115023610c420e80b7083205141e280ef04850136030802d009a0e145c5404d9086000c5c281bb001a12fc0168125170601ac070836d13ae027c5c4825306de03242de80d101a6074c09e8b29009a02d41a5872b17c615b4033406180062e1401684bf024a2e0c03580e106da027c5c484bf005a2e2c1c28093090a11340a580610691019e0298348809b027c5c48231129500d6016838d021d00360018b85005a027c5c4818100f2190c17e8b8301c202f40928a9313c6019c25f802d06da275c00681dd00e62e2a006c04d00020f144128035027a04ec594800c809b186c5c5400d801a013203cc09f171200b425f8125170603841b68403027a2ca45c1802d00f2210c0b28b8b0a5a014c1c286d080f32e0c3f2820880d7000c5c18b85005a0b8432c806b0b39000e421802d024a027c5c484bf000601e439581dd17c62c8c5c5838501260c9c3628377017e0d2448c85bd17060d2c2b6805280f3000c0168125013e2e245c58073897e00b403c8045897e00b41938485001e0542001c003017a027c5c482e7008a01cc0098b8a80e7190416189b30575011634c82e705ca219c5528843097e00b4410870d13ce10cc0d7808d17160e140498485002606e414b834902a21a8c15881ff00f900365c187e500e616fc2334003805a049404f8b89097e0b541c4800d0006) (q (ReplayFast.packedGroup 6 0x44c042803a800f001c5c2802301421a3402b87c9144d001e5c5800d0102000c0228079004616bc01a802f0006002404f8b89004616bc1c2804500f20b842218883028a1054041882d0126221405a82df0466051c0198041089a060400d825307320ad43fc82bd058e00a400383531732046443c8a9305d6156c05f873f0fba014433087ab067a223a01ac03507321fe201ac02f0012000c5c68385013e0b845c484431106051420a8083105a024c44280b505be08cc0a3844d04a6017401b82bd0756214c014800706a602ec54983e717320fbc05f401b800600241c2809f17120b8400d83ab051e076420a80830e5600e403c401b8006002404f8b8901260da400d800d0012000c017809f1712094c405844d070a0b7c170840b062a0c5c003875d1732051420a823280370024001804f05c2027c5c48253006a022c0048003013e2e24049836900460024001838505be013c211814d013e02045c482530ca220b400d82bd04d61fe201ac04d03020b4c328803508960f6420a809a809b2a4c05b40078012001c00140298012000c5c48b8b01260e1414381b70639009e0218a5080472e2c017800917060034202806d00f900160028b8b001a02c4022803f00462e0c01480a700f6110c0138b85136604ba013c00300120114441814900ee04ba011c02f00120b7c42e84aa804302c4421858f0191003e001800917160e140498349170a1134048835d06aa008c08482bc800b2adc004803f17160e1400680450162210c03080090006210c0078b87013e2e2401f8b8b001a10e40b08005009a05e401089b300ee2e140a4818104a6082c340833a804301140588026800b00240018b8702c210e4421809f171200fc1c280b10cc21c8c34787690d12032415f82b1000a0084159884309ee275435e805b02e20a7a010cb83061e062404e885300be0a5c1928415030e05040a1802080bf0acc421805f053e05c446a40618ae61d243478061052e12aa030c179004f009c0b987ac809b00241c2800d052e01b404740218fa20af2007c003005e00240268ac50d22027c5c4803f1716003405889cd0e46210c0078661004214bc5c286e302be05ec0c583eb119a234441f89d710ce1412026cac50d2200fc05881770cc21c8a015c6f510b100460178f588007004400680891706000c0d0401190c60044030808d170a2e1c0158009008a02c401e806d001a060401c8a931716028c1c280b5010620b403785df0bfe1eba015c00917061f942d780650bda23fa008c061011a2e1c0088009001a2e140c08423013e2e240278197008a00bc058803d005600245c187e50b5e01942f688fe80570024036804f0712094c062809513f20dd43238b8b096e2954149809309160d3a00bc04513310046004800d05aa018c5c38535015a0b944338061170a027c5c48253008a0284057801104ce005c623802b058601342d9830d0c821a4c2fc8145095900ae004800d05aa005c6238063170e02bc0568535014200441338b8b001e2fcc43380b1118a019c162868b00fe032c0598571142e149c4ab8003041d005e004800d05aa018c5c380af015a14d4050801104ce2e2c00787e317e6219c02280b10e7600ac0048045002e01342d98071061a08b42fc884e8057231403382c50d1601fc06580b31432149c4ab802a80231f8c02280b10ee6163400840638012003416a886700c2027c5c480450162029401c8a93080e2e2c03680a3070a05a402080b5105a008c39d82c711ba236c21f80a100c61c3c4568a4881130024022802f016200f45c5806d080901865c5800d00120e1402280b1007a01b40308aa50072028c041882d0a3a145c2ff85df103d0186004809f008a02c401e806d17120e14030829302d101860048045016200f4036802f05aa03045c189f9018a01541c288f5013e2e240498061083e03e407d81c101ce292c044802d036901860048385013e2e2404980c11706031402280b1007a0d0440f8061136605cc41940618012030404f8b83005e031402280b1007a01b41c28b8901260b544fc80cd00aa0d045c3881f171a10e454a8009093e01842ec8b87019e060410640cf80122e1c24f85d900c219bc35d816314ea0832066c7e302b5032e0048385052e208c30440c9801225844af806d052d030e03381b481831f9451b401b80122e24049823505e6006a039c009171202c4039852b036a1242017c5bb005d00de5c58329006d00262b18008802f000c00b402f800600ba05fc003031d02f600181548173000c0ae40b78006066a051c003014502d600180da8167000c08b40a580060292058c0030345025e0018096815b000c06a8b8e807b000c01e40ab8006116a053c00301e502860018194811f000c0eb408d8006064a045c0030321021e00189c88107000c0c14081800627ac5c7407f800605ba03ec0030f0901ee00180a680f3000c2a240778006059a039c00302a501c6001814e80db000c504406b800604fa033c00313c10196001813880c3000c09b405f8006041202dc00302610166001812c80af000c0914055800604aa026c0030201011600184b88087000c07840418006033a01fc00301d900e600180e48067000c071402d8006037a015c0030aa500a60018550804f000c2a64025800602aa00cc79f125a0062005cedf1d9613d4383800a8047) (ReplayFast.packedGroup 4 0x58421c82bd050e282a003cb831a861f942c7801b14fa02840038013005a01ca003c0290066008c0038011013e00240018a53018e157c0278ecb123a13d4024800d171a057c5c584151f523efc0498f1b170e372c0c0843900ea3cbc533804712e2277c28d801900163cdc314884b004a20c411c8369043206ca012c029001223e402280b117160e1437f816910c62a4c055882d143a1cea007c045108600fc01c803b017200c400787e3006a00142c38058801f00bc004800300522e2c1c2800d0002210c01288f50746024c0588b870302098c007802900122e2c421802501260e142c380591302181c1a4400f800a1d943b18059005606cc00780290c0e2e2a007c349068a0374007403980122e144d98b8b070a003401c829700da0292010c009008a2e2c1c2800d0fca00842d7800503fa1a5c388853300b500c65c187e500620012012c06d004900ee0048b8b070a003414b806d00f900e642180250f92015424f881e804b000c058857b0ece0012000c009018a2e0c3f28009018a2e0c4ba8043004a00e435180010b7a1ec42fd82f6807300240018029018a25d40128043170600342b58b8d02be025c5c240378162011401e40358fc602c4002869103de1d12019c09f1c0900a65c4809e80473b7c003c007017a2e1a00dc5af0012))) (q (ReplayFast.packedGroup 3 0x160048029008a02c45c58093070a00344218005013203241588348800f001c007800b1b6e00dc02a80451496000c0058db7008a00b423b87630e2d003e00b8db5170a372c4dc8d450fca28da005c017000600345c38dcb030200544dc8d451a86098c004800313aa1f94022800d006e1ecc01080690095001e0038b850142021c3e4800a800b000c3b285870009002e00180450f5e1ed42db849f0ec6019c23b40078052002404f8003001e2e3402280011716024c1c2800d04a6001c0178009000600a4006815f17161134129800101260e14187811f04d2190401b806d11ea0e6c054885305720aa400b8b87003a) (q (ReplayFast.packedGroup 2 0x1c5c28009005e00a4381870b008a02c40008b8b01260e14006803700da23d40058003001200a45c58385001a00dc0368509170e1c0c38585cb003e01140588093061e00145c681610872062442980d7057a125404e835f106a03243b2871680172e0c3f2806b004e17040618349068a037424a883500a5) (ReplayFast.packedGroup 0 0x721800700021c0405e8b868003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200090a000088004002000000000000010084000000400000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200090a000088004002000000000000010084000000400000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200090a000088004002000000000000010084000000400000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [58, 86, 91, 100, 157, 170, 183, 187, 205, 207, 212, 215, 229, 235, 250] 0x40008200090a000088004002000000000000010084000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
