import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043f879) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be344678c7)) (.fork (leaf 0xd619431823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be35c678c7)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102145) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c861) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10416f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbdd742e6)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ae15c29817) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1101c7)) (.fork (leaf 0x1b616c2984b) (leaf 0x124818))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e879) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb7d68236)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1b21842c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xe619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434831) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1b43582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1ca19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10617b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec3a873) (leaf 0x139842))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0x10615d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c457891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xe21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d88a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c456891) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43a859) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc658523e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043f841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1131e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c434851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbc5712e0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1021f43d83d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x103145) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f85d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1c5)) (.fork (leaf 0xf21642b819) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642b855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d80a)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb5563234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456831) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124898))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629451883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642b855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4561234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d875) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x102169) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc48831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21642b855) (leaf 0xce595242))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbf57723a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0xea1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb6565234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171a202c939080910c64c8898b16090ece1d983b50595101e1f58913080b24f416a440386620b2a03fc07f0f4d100637689bf0d990ffe3ac8b7f0ea50ff63538aeb01f20fee08c811b059d0fde57885eb013208d21fac821140e274a1f7c3b1075e0b2a11fcaf1047e2cd411d43ed894626ec57b43eb921e0abc48943a3874a0e8c16543e99eee3e1a197c32f1b710f9e1978db687cb0cbc6da43df865e36ca1ecc32f1b610c6e18d8cd287a70c6c66843cf8636333a1e5c31b19990f2618d8cca863f0c7c66243c1863e330a1dfc31f19810ede18f8cbe87430c7c65e43218642329a1cec32119490e461908ca2871f0c84650438d8642327a1c5c357189d0e1e1ab8c4c87030d5c625437f86ae31221bec32918590cee19d8c1c86ef0cec60d433f867e303a1aec33f18190c8e5ff835d06462fc21bac35d17d90c36573830c86e325fc5cc898286db026c241810a86d723cc4d0897c86cb1d645b9875686c70eac16543618eb61b6c393435f85ce1a8c474869e8697372c4208dcc865f36b40008dae865b32a43718caa806b042c01a8110864f01f403c432199360bb464e431f997232ec0b7c6ef15e205bc57c431d99522cbc655431b998e0c3c664400b801631dc643400b86be0c7c1ab8c51069a310c1a58c330676308c197831d06420c9c196831b00163e147c18bb28017002c5e0431b86362f3a196c32d17b10c9e1938be686430c845fb431d863a301a197c32f18290c7e1ab834d06520cec19f8c6318ca314c62a8c4f187e310461a8c2f183a303c1b08323063e2fbc5f88beb17be07e45ee436197fe04145fc435f98ce31d21aec35d17b60b7c5ee435d863e2f7a1abcc4505f6311a1a6c329069630c2194c34d06ae0ca4191831f1802300c5fd8bef17e22fac5ef81f717b90d5e19f8c10869b0cec60f434b86960cfc1978c1286970cec610433f9812000c605433b982e0b9c60c432f863a0ca4602431d86420c745fa4321864e0c845f24327865a0c9c5eb432d865a0cbc7c18f8117610cbe0058bbe865b0c6c5e64329863a0c8c5f9431d86420c745f14321864e0c845ea4327864e0ca47c08f7f175d0ca60058bbc864f0c6c5e54323863a0c7c5f0431d86420c745e9432186420c8c7bf8f7d17590c8e0058bba86430c6c5e4431f863a2f4418f83211ef63de45d4432180162eda18fc31b17890c7618e831f1efa3dec5d5431f80162ee218ecbc706372b9c5e1400b95c62ed2004c00916de002a18cc00916da002a18bc00916d6002a18ac00916d2002a189c00916ba002a003c009168a002a002c005162a001a187c0051626001a17dc0051622001a001c005161e001a000c001161a000a176c0011616000a173c0011612000a16fc001160e000a16acae915ca2c02167cae715c62bfa166cae515d22bf2165cae315ce2bea164c00b15ae0022163c00b15aa0022162c00b15a60022160c00b15a2002215fcab700150af655a800a8577294c00542b99352002a15bc859000d0ad642b80068567215400342b190a6001a157c851000d0aae4268006854f212c003429b9092001a14bc847000d0a56407800285232034001428f9016000a142c807000509ee401800a84f31c0400342778dfe001a13ac6fd000d09ce37d800684e31be4003426f8dea001a136c6f3000d0996378800684c31b24001425b8d8e000a12cc6bb000d095e35b800684ab1ad400342538d66001a126c6af000d08be34b800284571a5400142278d22001a112c68d000d0856345800684071a1400341f98cd2000a0fbc667000507d60038665000907ce0038663000907c600386610009075e003865f00090756003865d0009074e003865b0009074600186590001070e0018657000106fe0018655000106e60018653000106de0018651000106c6001864f000106b6004864d001506ae004864b0015065600486470015060e00486430015060631e800882ff18dc004417d8c6600220bdc631001105e6302800882ef180c00441758c0200220b9c5ff001105c62fd800882b7169400441598b4200220abc59d001105562cd800882a7124c0044147892200220a0c48f001104fe2458008827b0c8c002413b863a001209cc31b000904de18c8004826b0c5c0024133862a0012096c3130009049e167800081f70b2c00040ed85920002075c2c7000103a6162800081cf0b0400440e1857a002206fc2bb0011037615b800881b70ad400440d985660022064c183000902c60c08004815f05fc00240ad82fa0012055c17b000902a60bc8004814f05dc00240a582ea0012051c173000902860b88004813f04ec000408782720002042c1350001020e058800480ef02bc0024075815a0012039c0ab000901c6054800480df029c002406b81460012034c0a10009019e04f800480cb01dc000406380e60002030c06f0001017e034800480bb019c002405b80ca001202cc0630009015e030800480ab017c002404380ba001201ac05b000900ce02c8004806300cc000402f80620002016c02f000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2be227ec4fd15f113ee27d8af88b4f0c542d341cf839e2bb20e4c1c915d901b6001806c838b071457641cb83962bb20e6c1cd15d91b3617686cc847308e4578423b84762bc211bc23715e10b0e00382c2847b08f4578479b93aa2bda3cac9d715ed1c9e3938aec8e431c84576469f93b22bda33dc319159500260048ace8c7f1e9c5774513939e2bda286c2e70d3d0e46004863e870314342898b02808f011c33d8aec867f0e4419f8c93191632240908aea867f0e045758c6718d60cfc62980bd18a91e4e14f827c8f231f7c5c287e2838f071c5764781866e0cf416540cd81a20334165477f92fa2e5c4c1477d8552013c085477b9a121d8c68544e189c22bda250c4a105951de600486170c7d19c616f88610d0219c23bbc94912a22c123bac55916a6155a378c6f117f918f631e8f4a8ee718f47a4438187023202362c6c518511ace3598c388ee3063c0cb83628eb32bc404d82a90d751d26411899b121d117622e87459046245a1c2ce1d070a387a3a1ce6d127e39ba39dc89d113628c4576804715d51ce601a82ce8e6721ac19c897e8e631dbc10382d5000a0b3a396cd9310023642392cd671a8a3532391ce1d1182387a38fcaeb01e22c9c077471d8fde1f7a2c4ca490b122be238cc30909fd1c2e0b684fc8e0b2bc411e86bb09fa01ac33747018b0e1bda37fc99f12f91bf622b846709960dc2357c4350d5e0b5237dc16b15e11be65478a8b16091bde2ac8b4f0aa11bd649d893716091bce57b82e10a0e135227cc6a7070f2bac07c8b1901e90df6578809b0be61aea1abc21d04360b2a1a6caf7093a159c268432989f22be2190c2df0ce10c7e57787af16fa1eaa18ec8e911ca0b3218dc10f1646045207ec41b082e2c0a06bc981173625f2005c31d0de60c6c18f833b196e0c841c3837d00160ca41a68357192e326463380fd18a6322461280d715d503f66168c410dea314c64480fd18691bd66278c3d189a31846388c7719050df61be8c5d18ce31ba1c3cc67070e31c4642800b19311bce0cc8ce0863b33d467986f319c60c7467246f3867632cc1e083d3073b066466f433b873a1bcc1c08c8506760e1c63946f3992a0e0463b8c7e87030cec6338c6e867f0c8c62c433b86460df462f432387021bcc37a833b067e1bc419146f58d8a30aa379c6b318751bc65fc868317f51bbe6cf80071b411ba66ec80051bb51b3e6f3886b1bd11b2e75484871d4d1b263648af71e3e28cc78e46c99e3a15ac78f46c79ece0c647b4438b9ede00247b8438786fa31841c586b3069a30fa1bec3870d8e1b141be46c78d6630f2362cc2515de309c353419999aa066466a871119ad0666576819919ad0d2e6e6834b15f20c2c6e546bb846a2bc235cc4cb059a219c4be46b795de2a4c35ac6e10f4d1ace61a809d186d1ac6181833705a10aae57b82ab052e273a357c81d11391aa644b889d0cf20a5c16a469d8f5a2bba34dc8c905a91a665778a950f510996577826f04ca1ea2113c75304da089c16a46978d221ed428046958f4a2bba136c74f04da1d4a348c7b90f7a10d21d3ce6d1cde254a1b1c3a706c51a3e2048135081d1a3657681930ae20722345c72315d91a265508aee8d0f15c40c785528d0b05ac11a467395ee15a424f84d08cdf141c28482ce8cdb02fc06182ca8cd712cc25882ca8cd3158c2b78b028ccf208c4c788e71522243a332c5d1093a171a331c9d115ed19864a7895505a9197e4c28b77130d19760a784e68cb72bdc284814f09a919662ac8b510aa5195e57b8509029e135a32acaeb000600fc16a80f901e62c7c1f5465395f20c0428384ff166613e2328caf102ca193e12582368c9b267c4d28b048c970c04214840a87db0fb42a94649958623f435f897c8c8f1df43bc8b04899723f4265464590c60b3201cc03915d5190647d86408c873d342fb8f4e8c83218c4bf463d9e8a3d1c54b463b95f216142ab463995f220cc2c08a0d14222c1231bcd0f1a4918ce40e82d48c6316142a8462f949617fa30fc83f148e138a303c4a70c0b161c2a8460385560b52300c70d0dae1b322ffc55116c215522fecf31062a3cca2fdc29f022917b6736841f1cdd176616a85c5903a245a2d4cb21021d16967208e548b473ad41898eb68b3b3d442ce45a190462bda2cfcaf9106e0a3c2c8451f8a3e3d6a2cec51f1eb1166e5028a031609166638286ed0925164e5558aa5160916464fd8af88b032be44fb8ba713f515b63c186cc8ac31d743b08b048a6b0c5429a454b9dfa142c77f45358abe140c2bd85a68a4f293c2a84525916a2dcc4594521912a2e54449451f9eaa0c5c7ab451d8f221e3c166451790be1332288ca3114722bdc24e85528a0322ec45e8b0489ef210457c44ef95da1c845c0871e89d32a9c5568b0489cf13545a384d689c722b45ca88aa89c3208c54889d089b713ec5a684fc899b23cc4d08986899723ec16644c5862e181a261c2d5086a20c445944c195ee134426c80ad0a0e0b3a201c335080512de2c385890e9d12d603f8a94895f2bb433c875f0e51124e176878b0daa1b32248c16d09e9123e3c5848d952a29ea245c6ed0e9d11ee20e8419059d11de55c8a8f146e2b2a239c009157e29145558ace889b2a2c552844c88ab1ecc21a4451915e2e4c459444d95022e8453e443f937a26fc1664435917e22e416a4433892e) (ReplayFast.packedGroup 6 0x2bb43f787110fcd251e40b8810921326c448445d78bae174453f494580b2017407b49438bd617dc53c4941940e282416a4935894612542538af7152629ea493c8191021242e2eb8a7a9213206c40848ff8aa62ce42ad44a1893e128216cc2d90f65236e18387b291b3086410b82ca91af0b743d948d585020a343f1416782ce1e920f5c1e703d60b3a469c0d308f2113a468c5d10b8d1a2614e8281030e09f22ebc6890bae2bda0d0c03d034200da467c4ab114d232e1a08343059523264db89b90599231e4db88c5906a2012461ce7b1cfa17b47308e431c9922de4c7890e91671c1c3f787e48ff31c5436087dc8bbf2be428285df09fd11de4c983190ff211da454caeb01f22c7c07948a795f217cc0b584f4909b020407a484b9db23bb21f2cec91d3a0f92424ce731d0d211e7248e62908b392472e48439c4638e21a5c34b1c1921066fc8e0c8ddf37e470946cf8dde1b3a41ecd5d1ae120ae6ae8d768e6334d46a4472d9a6a353a1e4c3c91a4906660cc8d008e3b33a468046f1833233ea374cce919f51b261ec884d1ce90f661ec884b1cbd0f661ec88491c950f661df88471c750efe1bf872d1c490dfe1a586e91c1d0d2e1a5837f077e0f646e1434b869637ea1bfc6c706fe21146c446c78c7a210c6b9463d8c5621046af462b8c5620f46a5462b8c5620ac69b462b87921bc469343c987420f2468843a183320e8467e432785ce004c1d1832683330e340cc8cea817f067c0c581a30e3a2bb203cc2e7017e01f410880788c531da40ff87308adb1c4c4d982ed0dda1b642b6460185da26e43c786008bf329444e1452f9592256217ac5f905e908862fc8220862318ac188420d8c5608321bac6290a5d0bc631482f086470c8c63d83750d9232421c6c323071a1b1c63e45fd8bfa18f2372c6e50c7921462fe885091471b94428489f9df63c32449cefb1e15223e77c8f0a911b3b4477348899da23b92443ce930d65220e7358e80910339a4740487d9cd639fa43dce691cfd21e67208e5690ef386471748719c3638ba437ce1b1c6121b61ef8e04865f35f4197485b9afe0cba42ccd551ad1215e6968d408017002c68e48558016346a191c8550646316a42acc5718d90e2e7af838a87a73d741c543c19ebe3d8a1cecf5d1ec50cee19d8d0486ef0cec681400b8676002c683433f86ee33b219dc855073a0f4c1e0833f067632d242ac37719e1214e1bb8cee87173d841c5451f9ea6147a31ecf430c7921467a0863c8ee73cfc3b9484f9e7a1dca2fecf1b0bf91b9678c85fc8d973c5437246c59e221b12359cea50d650f9e75183e68b473a842d186cb1d5d168e2d18ebc909b396c425ce47109338dc423ce210e5b382c374c34b1bed0f7e6e483de879f371c1e743cb9b8a0f2a367cdc1077d0d2e1ec86cf0dd236fc1a58dce8dd31ba46ee46cf8d9e37aa197cd8f065d0ede6c683b6871f362c1c746ef9b0e0dfa1ecc84507b21bbc6c2872d1b291bbe3778da2908b35bc421cd5b1083351c41ecd331057348c378cd0d079333e41d0c19919cd0e36647837483331b240cc83c9074232b4646838c8333066466c46c998f21b1e62b8c6886bb2fac1ae43e997d20d721c5c3e907161b1c7b6438b87163dd21f4c3e90d921b1c7b546c987163dca2fec5fd1e5e1b2479245fd8bfa3ce2372c6e51e5a1b2479146e58bfa3cda362c6c51e561b2479046c58bfa3cd2359c6b30d963aca359c5a31d810f9e1f386cb1d610f9e2d18ebe87cb0f943658eac87cb168c75d43df87be0f941a58dd687cb1ba46f243df8d9e37ca1e7c3cf07be0d2c6ea43df8dd2378a1e7c6cf1be10f2e1e583cf0696374a1e7c6e91bc10f2e3678dee877f0efc1e5834b1ba10f2e3748dde877f1b3c6f6432f865e0efc3968d9c877f1bbc6d543b787ce0edc3968d9a876f1bbc6d4438f87ca0e3c3968d98871f1bbc6d3437f87be0dfc3968d9686ff1bbc6d2437786ee0f3c19f8cb1077d0dde0cc8cdc86eb0dd41e583b7071e32ba1bac19919b50d761bf86b30d8a0ddc1ae83750de112b63728aee894712b457c84a3136a2bda414cf270b123ca20cec9b90db21e2c366414385da06740b381429023000443388371021117622b845c904f115c548845c8e332be42f387188d630004358481385da126c0a48142901f0b9c05a809500f12036069820f053e18840d2827c8cbb0b9c04c807889e32bdc284865c85a3000416d849905a113ae173807d073201e20cdc2ed033605a40a1436186c22bb211acaf109d613c411a480b952626dc53d440185da1002404c40f169a1042403c6bf0f0a0d7a3dec05d00860452034c06900ee10323d7c413164610323d6caef0f5e2dd43d646bd8d4a0bec3de89510d7916a62d4811289cf139c57b4599937e1662059c2fb016513d627a8af88f571eac57747a98f522bba394c72915d92016000881090070c5452a47f793a62bda3eac9f715f11f464ff8af88f9327e457c47b9800a216a3dac9f515f118d618c863481eb03d45754473934a11ca3d9c00105a11aae04e8ae90d551a4e001869286270c4c4d644d189a22bda3d2c2ed02851c0e18787028f470b9c03c40ef81de2baa07cc0f915d503c60788aea81e703cc57540f781ee2baa01bc2df006d0c96002832489b3136457b44cf899e2bda26ac4d515ed134e2698af689af135c57b44ff89fe))) (q (ReplayFast.packedGroup 6 0x2dae0ae8af096d3051423d4b61935e2abc542405780ba015c0e54b5f82362baa5aecaeb0fde1fcc576803f01e52d6e576815103952d363f787f3039112b618d80d901f9057e0af818f0f4905460a884ad15ed2d2e36084ca968f271c01a868f059d0ace3918e26844b227411282b305a9271e08c8091022101be078806f01e5081e2af89c683ff342468581ff040e0b3a5a2c4831687026c20440a9838e02a40e44b41820603fc4044b39823a047c58142d9872a0c1c16c4a3595da159c57b86e1146a1c82599c09909d5119e22b846710be197a1c6cab907192ab6523848b155a138a598c80104792b464ca8487086e261a506c7e510020df2414c30f05a91bc63f28b770fcd0f26464895886bb0cb467b8aeb06ba319c378863715960f22372c8290dc9221e506888687cb2b4450683e48d8b20a436245a3941a168a429c32d10a51b3e50386ce8797281c1e5463d865a2b3c31e8d76879f281c1e7486d940e21b21bbc32d06ed0cfe196833e83332b3c196819886770cb419d437f865a281c567837e86972b3c1968a07069518ae1968acf0c550f665678a07065a0f621dfcacf065a281c1df8e38965f2b3c19686f08d8f0cb456786c696572b3c196863d1ae12c8e1968acf07910e861968acf07410e361968acf07190c8e1968acf0645215e0058856914720a445145fd905217f2428c82910a11b2e41486ca911b2b44446488995a222221f3ca0d07cd1ace5068e950d652c7e5688ecc8bdf2b44767447f8bde160c23f82ad0c2a0e4258ccaeb023600fc07c4b1582d61e92589c2cb06c62c461838408961f071c02c81cc961b125457c48ef859a23bc40b890e961706940d382ca9613155c59d855a960f1c946988d388f771efc3dd82d494932bb41408193038d13de524855086170c2c27b4b0181ee2c5c07a4aff906e287257ec911171a244a477c8ed11de0b3254bca91152d2bee05d811095eb10ac09c82ce8857108c2158b0295e71a9c5774ae995e217cc0b6823695cf26bc4a0879490ab232442a82cc95cb208416a4ae1959e0cb41d0877b0c6d2b7e2b8819315bb154c5b2855495b726844c44ad990ca2b5e4c7897e95ab15c40c58556959b217443082cc8a37282c28d8af890ab2bdc548881b0cc5002e196885515aa33dc5698acd00152b561bb800a95a707bc6714ad19d86128c762432d99522b446548cab15a60cb45774ad382a22bb2568caf7095a32aa567c35d15d52b3619f833a8abb064c2c2855c81872bac0618281007603c2565c77b19c92b2657c8309144f161427a490d8d4a255448643c5878a0ef40784141944e289416a413f828204fc2074ac5916209b421a4abf860210643d74ab9991604846444ab795d61424283866f07f600e44544ab588ae113a559c8190cc508be11781f905992ac60288a33807600da4aecaf705aa257440f82b5113915ae519856a89df2bb451886e109dd15ae2b58af6846313ec11884fe84e318fc13887aa860b0c143d94aad906e0b32137c26f0ea1191e3238692955319bc26d408d811a279a2edc5db154f17242e34aa183262a662b4855293f710d44fd4a97935e29f24fcc9f911392a2e2c488ae8eb717a42e3436195da1d6c36d836116e21ca2045c08b13cd2a262af8b02950f2a543d54a838eb60b52538c66f09a9205640a880494df2be40b1850909b529b63528a6195de1ea45bc87aa87d310d445a432398ce0c8a1aec3e9008e0d7252fcdfd1c2101a607a80f100d2015c1674a5981ea015c07841ef9a1207bc6854a559cda10bc7374a5395da0b3c0f5803f135929462f9830908122d6c20a4a4b95f20ca45a584fc948b3b747784a3f8136042a51ccaef04aa1a9434c42ef904a2b8c1774a2b9a121dbc6854a2388f2287e089868f07f5198673686611cdd095612c82551225095e48b8257121d287640b8804942b083c10882ca9427023c0594a11915e2e444584a0f9a121da46854a0d9d2e266c74c4a079b7620946de49dd8a0a2772502c82313b528066ab87bb1ab127fe141827f160527f61fd80f293f70b54357881d13f32dc444d49f7929e17124fac6df1412144a4f9c6a701e127c636682cc93d709cc34e49e99cca39ea4f3c07b0f4527960ab8b02906310d416a88311169085639082150e4d27762818b0293b334e46a64899912e2e3444c49d78d4614324eac6a51231274e33182730d3d19d633a832093a3208c112c895044a22722ecc407080a1a942ec49cf880a0b5440e8914939b064c4e5c5690cb127264118a9f121d271e2be855c92c32bc42f9816d0eb1233606987c1853e042a3dbc6a512c11d2631f82550d39031654f87488183030406282ca8d371a6c3dd87bf11991a6e3db87bf0f821eec34d8b04919b233416a49c584722cc411d49c38432085c46549bb8bce17d453c49b5861624c420449b38fde1c1c3f4490b8ba2242a4d6caed03922cb40e749ab831618124d4c5890b0a22aa4d3c1a5034e0d8a4d1c4a312ed267638b81930fb9261638a8713059925de38b85528f37063c165459b95ee2c142cd8a2b0f350a6e23c80bb089d089e45588af0536089a4b8c70f0e1a0b324b7c677064125ae24d84990595258e3518a9f12c3208c45b495d95ee1a7c3ca881f0dbe0b52158c7950562198a4adc9b113660b324acc8191009254635287ab04b2244a4a4c19f0316) (q (ReplayFast.packedGroup 6 0x12a446d466d859619b401b4a1d890e00d2384c7090ce1285e57885f30d09283606587f28dc7355c3dd8d5883932bb414081c8878f0f1c4be44c5885a1312102caeb05ba1f44454420184020814581415182a21b8c57647f3812e1e8a3e8c0b5016e0b2a02dc50b0a522be41678a1700b511862308b028f9317bc77046b98136180a019c03311cd16e63f88a2f0cf500ce0198619158e0dc44c740338c361afc17686c1059a16ec2da8ac700661ae45a58a0d0b7a1b0c4db89bd15ee2be42dc8149010a2bb457787ef0f9116e62dc85bd0fa21fca506c78715dd282e57c858709e920ee57c858709f9146628c8a0b15f120e636086bf05991fce576818f0d821afc21f8af9162a2bc23e8ca750c3616f45778ac70fa21afc5b947e382162c9c08640df8d82037a3e8cac70fde1e4438386c1087e2be437d8a0c8f931c1c50646fd86161eba361c867100a20d441c87ae8d731b0417686bf059a205a301c40f169210322a2c2e3059d037e0dc81b101bd133657c87d116fe1f221fcc09b081d070602685a881b32bdc54889af01b100ce0198619158e263c4738370829b013416740df8fde25c43ef40db8f0e2a5454240d98fee2dec34f403385da1b0435f82cd006610fc4738946806700cc30d8ac70b7216d42de86c105da1afc16680db1192036457c816b15e1036e57c8aef0f0e1bec5778af701b60524576853d1165036e3d2818f15da14f445940d99036239c27a830b00b3219c40240338c32186c0198ac70c12184c2d685b90b6a16f42dd85450a620164579866715ee036436086bf087e0bb416688e7106e070206ccaf9029a036a02cc6c105da1afc16688e701be239c36082ed0d7e0b34431898f0cbe121c40b8aeb0d86016457c857b099a0364243830b0812026c57840d9900a297448b842d084a2ce4581838701b2044404d8af081bf218c4c788170cbe016457c857b134a267c1fc842d084a254c58180070c060f2445080df1139180e57b8aef0f0e036c042853d0d710fe648b8a9515dd05360a6814915da2bbc3f7878705132a5431f41c190c628720dec04b059d052e04d8af081bf28bc5148b0481b71e9426f84d680b7000c16a405991ce10fc4a340338c362b1c30486130b5a16e42da85bd07ae06f402d854505121b0417686bf059a2bac5a58863006602140e08b5f029606b402c86c301be036c5688a5880b32bbc3c38059050e2dbc576405996be2c3c5c688b300b21f8a0a5c14b119203f42bd892715f1052e26b815701f900ce3d283f90d820bb435f82cd10c61b0c5a58b5f00660bb45a586c10d7e0b34431800315d61bf417682cd15de05240a5828d0f0e2bdc464881907922a4c3a4869d0fee09e430146fd95da2bbc3c3853d116500ce5c68a5900662b442d48af087f32da4576847b15de02ac3c38b308513016c2a281bd0c362b1c30486130b7216f41fc8aef16e62bb4575803f05110fe61fc8aef0f222dcc3f98aed0dfa2e423f1c8010585043e41d880481b72d7c36180df01b62e34019810e8d73204c57688b315dd12b65498a8487f31e1c577436b86d626841e3c8690d710a265768b6b15de1e1c5a6879080b706f41eb86190c362b1c30486130b5a16e42da85bd14ce153c3f18aed051211ec533886b00b6239c4c78b8112fd016e53387e315da0a2423d886b05da2e6c5a586c30d821afc5af82cd173a016c575847b16be1afc36086c3146220641e48b9701ee011c44a898e80b72db41e3882516be1afc36086c307f2296407b803300b612b429a8af9087e20425b6caed09a20214577878716da22ca5cec2ed059a2bac4358af7146220641e48b9701ee011c44a898e97371f8c5768b7315dd2e5e4ca865f114222725cac9a10c3d2e063618b5f17012c864db8b8a84732bc411e8b2104712cc659888b285132bbc3c3828916da22ca3f1ca6710d62bbc5cb8b6b0f0e0bb43f18aeb007e1e1c17680850df6072c57c8b7316961b0435f8b93059a10fc1e384d115261b8440c83c914622e5454247e38f4a1f8c0a5814916961b0435f8af7059a2a4c4648a8510320f243fb830b13be13d25cbcb6903821e925cac9df13b52e4e3618b5f16012e465b487a49717218c4ac4b8195d6010423180f696e71e1c3f7879096d7080410280fc8fc72db43f18b811699299e533809f0aad299e2ab818f15da14f4533878715dd299e4598aee8dfb027c0428b0f039a028c23d453d90021bf20dec3d70c362b1c30486130b7216d42de853d0a6206f45768a6716d62db44598aee96db200437ec6fd15e12dae3c38aee94cf2bbc0de8aed051211ec3f7878705da15ac5758b730abe2bdc54986e114ce1b0435f8ab395ee0b344648ab294cf1e1c3f78790928b0b3421f883b10c620121fcc6c312890a260ae8af083832dac23d41bd96da15ac2b1856905da2bbc0de808501fa0a243618b8b15d506f63d281bd029607045c68af715de2a4c3c38aeb07f2299c27043f981fa04bc07783f9135e2a1457884cb0ff2200437ec09b0d750fe627a83f90dfa1fe440086ba971b1b0c5af80f897170a1c58c42898f0e1e443f78288970300fc5754b6d96d22db25bec9850fb92de63618b5f16b90a2607e82010512073c01f8aea96e703f4097879116df1b0c07e8b6f006622a406f80d915e2085c2f5809b04752dbe18d880111652db60c787a508f6) (ReplayFast.packedGroup 6 0x242c5d38a7e84f309e44f5424f849e2bc20b3c14902cd310668f81ed1a4130fe2b888fe960f35146a88b06987b01741674c3b8f923bd2592c86710d20b32218c431122d1e6e0cb879a907b20f4367407981320e6403c4833948e20cc43486811161104e2088b25082530e623d839707e130de6ab824b1ab12a261278d311ab234e45444c35853e064c14080b90c3609f2619cc2d18ee2ae41d04c318ad61552617c5eb0eb10e361c68c2d98a602f462a4c2b9a7635344824c298ff638523c2c09908111e0e3c187850599309e4c78916984b15c42aa43b3832e063c1d94c238be6026c205830b06020c241fd8c231161304e0488c12905310a44a7882898471a0c0894c21808e011444d4b4395d6046c5f045458be62d0a192c54508f60c941674c1f861217cc5a24c1d883a024440443258cde0c9260dc30b116130663c38790982f026c5ab4c15871e35846ba4c13885e2022608c3950595303e1cb8c0896af2d5c2044c0d89e230225abcb570815302e03a82ce981311ec55f840f01220b3a603c14909a1301634180511161300e0b58812871f22341c746cf911a1b3a1dbc88d076d216e446885a865f2234197437f911a0dfa1a5c88d06950efe44683be980311e41c98bff8136202401a847a97fb2bdc2e8849709b1015e57b8aed12d60b2c0a4805697f70c2429249fd95d602a44fe4bf995e62fde54a890e97eb110c223840897e71be453d4bf1942a2bc25f7ca17041e2bc24b5caf7059605244b5482990520b3a4b5caf712d619bc2734a8b8b0a2a2a5f6c0b9024204425f5c2f90f652fa6207840d090e0c2c45a40a1814602840e64be795f20c2438c80a709e92f962e7863497c7026c0c84be195d600fc4544bdf894e155a5eec4950ad2155a2fac5e70bea2a025edca9511c229f25ecc6d516b51236473848c94f32b0c4798a7891331d0c72c46af886a1abc33c88988a372a4c57745198a32146c1674bd7932a11644bf88e696ab19fc5aa4ba38f762bba481c90317462f425eac35d1a7524166b18d310e61240e48289030a252f4e434868111552f4648289030cc51f5657c87b517461f525e7c98f10be197a5e6c72916e21c9a4e7c4d102a3054457741f383ae07cc4e74bcb95de1a8c3c6863e8ea719fc3af875286d72b0c0db81b10d820daa5e4caf1053e08ec05286ba944f2be45138585014e13fa5e3caf7069a159c5e2c0ad09b1289e5138af897872be40b68a0a9783023c58e4bbf851a1f925dec16504712eee3f587fd0fc92ee63c5878d059911862348460976f026c23c8408911b360c1468d808677223419d8b3f19fd0cee19d8d16967f34246858b3f19ed2ed671a8e3311d52ece46489f097632bdc3708823175f144c5d18662975b113c22d84531605124657c85e909212eae43286749563065c5584ba995d6118c022871e97371f44193478995ee1fdc5c7879483db1e2457741e983da07a45814ae788f200d20f7cce50e3a2bb46898d1503de33dc3744ae5902e0c7440246dd9cee39e43a18e591089036657b8a9112822b9c06c86dd15c9216642c8d451aa12da657b8a930cc522264c788e71311221e5778a930e911ce61b184790d1e1ce2382c70515f117be44385ee8d671acc2f743cb8d6622221c7c38f07950dde1bb8d16911b0cec68c45ef8bde22321efc5ef1dc50f3e1e78a0707be381a590c3cf1c051fee1e78e0087cf3a441f3428d8ff60a3457547fb95da1fec5774b0d83aa2da2509c02114252bfe575811b0fa203da1e4c1c3079129663c082cb09422962573cae715ed215642a8af692a32544577423f95e217cc049823f0106103251ac8e71735057e2b88a34820f1e1c4054101828a057a012c107004a04044544ab1816e2ac2527ca4f148e2c342ad49b590ba2bfa47bc5f51369231e47b88c6928f2a444d78a7a91cb23944a349279362249a0d0c3350341126624c830711ad1c2e57c85e90e150fd61fa8af6864f00341934189809e062216cc33109520b62571c8fb16411c2633b870880b714ac02d449f893e0e5416e86b081ab084406a83ab0cb91c363c186d50e1a1b32484c8e512110bae4128ae305d50ba64128ae305d11c76429871c909b21345754ba5811e04425a4cb4915e12e8654a8a7e973b1e1c53d4b9b9586036a5cbc823153e24625c8c4a715f12e360c98aec96ff162c4ff4a9791c22abc54b4b7b88062dbe2b3855296db3a3c1f34b6996d22bda2b9caf70ae6140c26c4b6992821b7c3fb4b558ebe1d525a4c29f047d2cc602881129653084c3ad40ef81ee2ca407740cf88fa113a065c0cb019e0b2a05ec0bd15d52c6e0888b1b02252c9e4438888831302dc0c48a32963f0e84591863703de33da58ec111163a0452587ce770b472c7c74585a28e67263c39949c5938a2bc2541c75f15052c0670e8b551c3d212642483e48c8b21943224aa395462bba56bcaf90a1205945254191853e04420c6c18d03220b2a098cb0115d504ae4ee812b026219ba544cd4d1ac10e365758c670719284e1fd8a12826f13d409b84fc8ea31bac5238751170a1d5253acaf70dba198a47ac8f111ea0b3201ec1a7001a0cd401e866c94cf2b0c166851d0d7e1f721c0c11d023e0e041fd45658aca2a2234acaef152a1a9434a4641931e239c56c8641059929761cb85eb0cc92966181839511ad28be4738ad691b7)))) (q (q (ReplayFast.packedGroup 6 0x21141968caf109132d61cb80fd081d32c61858ac497d315b45f44c8f890617ac04d85a906e61022629c9a1179d30d604b811282e305c457b494f81520ff22e5c04d00d90f8e4a78af687bb2bac1ee83e30b962ce40984be9921220e25ecce671cf52e6e025866e972720e42914b8981362c6a5bac6bf0a452d8e1df89dc922b046408e811b196124164c78c2716ea2452409cd4515e22d8c409890495cb323c6844879802600545cd485b90c60744572403d8022003c01e43cf90b60f3a197c32f079d21b642d886c8a3f0cbc43643c18a3e0f021cec51f07391a5e34b8878950f1a5c72949cf8d2e39421bbc37717b10cee19d8bd8876f35ec1db46a79a2a273a2fbc5f715e116fe57787a30d4e2a1a0c6c0b9031903360668af0810f16fc04345dd9712177246fc60317d1206e46f881a961b084c61a490398a62be20f9c1f503e516864818af68a4315c42b585690b421482509c1f1161927065c98aea8c17007c50943c983720f221a2c86b0689129625189c0843f07b410f4167894a059a2bbc60b0aed136e26d8af8820312ac0804499872a1262625c08318951b3e65a86ce818b115c06244cf899e2bda631c10b119a318a291c98f15b505c608e811f167205c4446852309a532f659c8afa8383046c0e0418d8502063233ec1710b5119d633e867485ef0bdc3d94c2f851a0a043ef4c2d95e20aa404d8c2d185d2c8e59186ce847b1aec035823c8c7b3514615438f8c7a0e3a65dc6ed033932e659c88a8996f18dc3964cb59a622c8a58bc049059d12fe57684b9097e07360e68b17039507be0f789ce98b338a462c477d87f62c6a066c5e707522edc1838479013630bc10b8219019a1df4589494f93ba253a0c6c18d0f2532ce24380d69963047c57b8497111a13021eccaef07d6177413883d8995f283c5158660995b1bcc1674b2d86021eba544c301059d253e44684d2902718dc0028a8903fd137e409814909be135226cc81d129e309a269caf709b22cb42694cab9316267c4c3420184020b3a654c09b18ca1a0c50c4ca78d4a255457e4ca5954617444874a1988122d1c185830f086a22c22bbc5770b9a2862651c2a304f9286622d828b0c6905c657b811d023e28641fd415588ea17ac1d48af70176026c5db86b90d1e0dcc2d4811d023e0fec0a7817102aa2ce4446817509a531764d681cf02a2198a125cd571ab206161258c5c82cf06140b34ca188f20fe264fc09b05521f8a5b1cd451ac2241464f86e2899f13545b184ce993f28ac31b4c9d86162d5a50cc14f02e1016e50c805a85670acc62c4c7f88f231fa64dc425085a2c0a64cc39301fa202264bc12f025532566bc83b6905310bc4144b118bce0b2c1f78b109927344c4e74c91812210bc2054c8f8c52342a3c2c3b10f0932367138c5899170aa41b64c89931e20e41b84c878dd218da642c06b0106180a641c4870886197a640c047008a225263fc097081131f606687f298f718dc69d430d8d1e1024185830c98f318dc39847739cda39bc52a88288b3b1dcc2ce4c759bfe3842414c955105131ce7308c719c4e31647264bb595222ed2637c59315091da66848d0b03fe0bec3b44c6d9cc22c3a635cd75071d31a631b8d3b1a991b1e04d8bc88d23026c3be452b99ca2bb473b86dd14aa310442181ff10821b1c36745298a5214ac16745af90462a4412b41a1809e02dc0d04167842e059a22ac69108a9021e2d783ef010e13421c2c5a9070a1f8a632c09b0fc5318e40087dc975705bc11b438583022ce21bfc67d17550d2e1a5837f10860e146fa42a79082210a14bc2a7052e245a12acaef0d4a09545304c61927a2bf25ceca9517391ad65778a9f0d6920be6ab824f1ab100263ff800887b3254416a432d865a0f6472c874310912056417881498bf0ea422c829a93cb136426a8aa313c9231667b88c4985b076408548c5965630b2190c6810641206e40d88c498bb093c1674c5b94aa0b3c620ce6d085239ba616c63715960f925eac64d13112ed6411890e8ed31da43b782d4965f206c4634b1f9aae3582553c479147d1e3654a8aee84df09d4137478b87d6095416a45dd8f161e3447740398bba2a9a01bc039006d2b3e1a58842940f05440e6484f909e1672446c5c90b9a2c0a364cc41185a2f521f2cc41185a2c7a196cbb5185a310444683e5140e2b3c19686c91d0d0d766168c4106b92b866208c2d15c1210e5da88428c7b30b4620863c90f32ed443c45a5976a16920cccc2d03310d2e6168c41069518ae6168c410c550f665da8c41185a22341ec4b2b985a2cba363cc2d18821b1a591cc2d18822caa42bcc2d18822c8a1d0cc2d07410c8e61683228c6f310431b46439882215a005cc41001634b46a1451f8c86147a2cec6430b3931665da8e3c97b3310469549cf988234a234bcbb51c7d038636a815117b203840e3431f863e273a22ac69708aa140201bc049006d101e13884068b23016c2c84c5782921e924e7c7ab0f5a2a8c4e74c5589a227960a8863e877f0a640918ba482e313544f284d102e213521bfcc41176a30b41bf884316020efa37dc6fb0a79314e2f98bc298a31b645b4482b90560e3a627ca9317393136183840c989704f406482ce989312041c84c47816202b40e74c459046309a621c8e717412c065808e088c87190c57849eb9aa61c92485c5d11546) (q (ReplayFast.packedGroup 6 0x32a434181810cf91f5638a8985087e26d21f4c541086a0fa23b2c86b0aa516de1d485b68da7217443086d28e4b2a7c2a046c99a8a0e3a34cc3b7079d17f63cd85528b9f0c2c41f8bb68b6f11e41fc45a195e61a620fdc1fb059d15063528c6087d328444c787d4870b095c112891684070d0463e88ca840310a4100415780b62bb40ab8aeb070a2bc457785890b1e15042db88230b0e2be454f84a3093a284c1f483a90bd6263c359809b08f2080c26c840e870b2bac0ab885f0b0e2be44c7882300b62bb45778a9f15e2173c2d083850882112c4e18c2c8b9f2f3c24382a903c631921f4c85f131e268441f83df07d116de4c7885f096612c44118c53179e121c2f58aef055206243e88a9f0cd60fbc10c83f919522ccc4864203875212c425980c110be11e40c4829b18be2ad433580c50f6e025c57982d5086a1e8c44d85b70406306c63f45a1953e263c41187b707be1aca2cac50118410e160c58553070a15ac2b489f508690fc673b83e6830f02e40c3439f9452280c34f43858316154c61f876482af162402d8aeb15e2055c57c8aef153e16842ca805b15d616845a8838508ae0e7c067438596a22bbc0ab8af915da016c5758af10b422a7c4c78823120a258c4e487b715e60fc41d48af3070a1ac40cb818f01820b2c10c865c8b2b2fa42ca86b315f2249c54f898f1046173c4d086a3100e187c48c867f0bf91656493885f0ada258c3db8985059a173c1bf86810b2a17ac1d4826d100202ec23c8ca88d670e7c22b829b0a8217ac1cf845708f20a6c1fc89c30c570f542e340cf8176033a2d0caef02ae2be4493856d158632222cac43510660b521f8cab107e2086433543f1896612c455887d110850e1654f898f1046227c1c286d90c890e1632c89cb0ad616820bfcb211c29055e5788aeb00b62bb45b28aef07e2055c0bf8457075211e414d83f913860f543ad417f931e0ea454f85e90b0615ec411890513921edc579829703aa0c3c1d480bb08f2026c1fc868f085a20a41fd8b1902620a1c21d8bac82af2bb402d898f15d62bc41f88aef0bd2160c2bd8b65179e121c04d8157072e0ef45ab83f9060e0f5420f85c7042e1f440bf828b0ade2f920abcaf107e22bb44c78aeb179e026c2438aef13922bcc0ab8197031e253a0abc98f02ae02f4561837082af390c2c287231c122bc45758aed00b6263c5e78b0d1ad6339419f833b19ee33fc63b83230dd21a9c69f8ab915de27243648d530e4a32541ae858907e22bcc698863d18d62c8470a8e2b139e002c42c83cf10ee169472c8e651106026c2f48487104624143258c6712c63c3c7418385061e280450783fb0c5616a40988111107a1a0c4008dff04da38444c28c8d121239344618eeb1cc22db4359859506a237d46a281568b2b0fc4576805b15e22bbc4c78aeb0b0a2f3c2438823120a27245798589070a075436f809b0bd2192c18783fb022220042d4868304de247c1d88e591c861c8c7048b0d1ad6339419f833b19ee33fc63b83230dd21a9c69f8ab90d92354c3928c9506ba34c431e8c6b1642385471589cf1cca28046338a0f0c5620f46ff8e11191a230c0058859079e21dc2d288831d062db43598e4d1cc2258c136898512123bac78785951bea35140ab491f8f0e0fe43d684c510510a5e2c2885f0b1210d448f8296929f0fbc588893d8432203a262c28d16310e162c28af115d62bb402d898f10be2f3c57789c90b1215ec2c18a9f07e2026c2f484871046241432587b7086a308448f83b1127a14cc4a782870516326c2058c23061613744588683070a09242d884c4927b2d942a985950ec9247e21a848710be0fe42a284d906160b5429fc67f11610fc62c285891342217c411898f15de2a7c1ef832d10be208c56188c716ea26145c9878f13721b9c29f417f953e208c48c8af302fe04c41f8841b1671236e1458be4852f161454585250cfe0a5c16a489f8cb2272c2b5857113ea0892421c4b30cd61c7e1f787f28a570d4c1a8871e87bf24f44ea432d886a236c418415799ee339457683e50a561cc42d1883d07be210477a8843113e0cb40ab48db8cfe2842425c27505a921262b682cc902726144f847d58cfe17623c6c95b17160b32139c56b0ae215a434f866304e60892003c00716091d962b5889c8bfb2be4202891f124617f21fcc5eb07f11b4e166895b0db2198a2e7c83f134215b42e746878d1e27f22fec6eb0fa9173e5e982cc8b2f02d461a45958ae22d942a98687032e0fbc46d82ca8a7f1b4c36643bd877a0f3420743d384ea10121cec39d07a514b62f587848197032c3c9442590262c7a1eec28711510dd63b287671609061e1408187194505fe2e783dc82f30c8c37441759c2a05c671589ce82af3b7c7788f090d9617f41ce884907a5016e5768ac702fe186429885890a7e1824578817915ee2bbc4c78aeb0b6a16b42de85bb0f1a1e1c26984d102ae05440a7814900b62b1c30c898f0a2d016e02d815715d61ac40b887d1191d016e1b8885f017a320c616817101361a3c2078409022205d426e829915f2165465a842b0b2e28e402d83750a5908062178425040105e657886190c1205fc56385b50b7a16ec4c78aef1046145c1b8885f17d2320c57c8545013615ec276840f04720df40bc8299160603f42128904909316743628f031e0a152c769884a865b) (ReplayFast.packedGroup 6 0x103a35dc16f0d75330e00f8019012211ec2074cc1872a0c1c3d74cbf883a024408c80b2995f17cc20a4ca386c6151238dc151051a011c38d81c6991f0e344298cff192618f2642caf9060e12a44814c7f860e1512630cac311ce29ea624caed0e0e0d8261ec7170aa130d610c880f15de2bcc03e89c884a72bcc03e8afc849b09341298afc800f252c64d8953000d30ce4d58af88f571a943d54c2d8c7a0eda591cd45164507360e68aec984b31dc55c8b2a98472b0c6444c21892a161c2ac4c1b9bea0a9a601c8e912c52ff641b89589417129c50541ff83fe1dec57640c98192029c11b4be795e205843ac49ad935a02a461e4a79955e29e25f2c40f090e22aa5e2c0a3015e08da5e0c8bd148622c2433c371130e219c41c455d8ae215724e7c9cf15ed2ec6518840697172a445c54ba18a3a250a5c9c85f0a452e2e4648a7a96eb2f142684b5191ba314a58fc98f11ba2a542ec4abb95e20aa402987b315d52a6e4d78af8951b147453d4a758b4a21ea538c1eb03c91fd655882ca85eb1fd417a46b58d461ad2393c7ef0dc21c9a529c9710429179646e8a9b12763112244c5e509120e42524ca950bb128064118a91080e089433b88c914e9273e54f89ce93fb0bfc16749f595de1b6c39382750f5927c657b89dd94621b8427049d58f0e2b0c24649cf95ee28c45d849998be231224b9c78712932a543a846d795ee28c436b89b909c120ee57c816d10750bd64cc82f4924f1914444467b8f0e2e8217acabb151a19ea177c801177d051e1ed814705ea0bba48fc8dd07bd245664282ce8717067c1c5894887a71eb4393821507a51c4638885fe912b2bc415488948d972be42f38be688db014c15487b288d73c3c365416382c620ea17ac46b05ea11b2486c6c10d7e1e32472caf90bce2b22461ca750709227e0c58c24912b2bc42f4816d0d75220e3f787830fbd210e38e877b192520ce4c7864519051f5608c8bc08f8b1f440e047b3890631923b7c49d0ab51db64de89b48ea329fc5d38a7a8d6704645d246b181760aa404d865988f22d1a2d0cd61076d05d63fd81748b032b0c621457d95d6319c61944dd82a22922267c01b00320074529446f9c561a5a21bc56b0ae2101e411889487ef12744e543e992ea25cc3ee43c1893a2dea153ce090e460a9a1c5cb770fc90a5e1998c5e84ef114c4ee4271880a1db437a41f1921e24641c981f084170c3c21a41f1883e20220f0cabb0fe21f920eec3c10715072e001876f04150606048811282ab17ac1f785c6810f2bac576805b010e055c57b8569093a23fc0f081e303ba2bc40b3815513860fdc4654155979e121c632413f95ee2bb40a784d50162072a08ac219042e2dea043c11515da016c0ab808715ee12742b48c53088a0ecc2a9411595da016c0ab8087022a2be4577885f15862abc51a8b750a461b0421f411595d62bbc3c38c530b12217c57b849d0ad22bbc578813f0176160c2bd891503aa268454a898f02aa25dc2a981150d0626a4136830b0f661e6c10c880f00fa2b0c57984070f86148a08ac0bb15ee15dc2b48915093a2bbc2d4843708de04c41f18af3050e0a6413880f3022a2d740d7808f14e105565778a9503aa314c42f85e9131e10ec22089c3026216a4561866515e61a0c291840704ca1f0c3e284b6827f16144d08c5310be17a457b849d0ad22bbc54a858907d20cb42e88bfd11a20bec26084dd15d6086410b89c30f6602ec165879b006d021e5778a9515da055c57b849d0ad205545778af100b604fc575808715f21e1c37583a9131e2b0c2d8837109a21b0435f8151087e2394409413f82aa2bc4576815700b604fc0c0813f0bd62be43758aeb061e162404d84790176173c34783fb0b521a0c3a882770b01060657c86eb15de1e1c2f5898f0b122f3c243809b08120c2c561858106e209e413b87c30f8a0d92043c3a9179e121c04d8af7075e0ec43cd84df07de160c2bd8569093a16240438915022216a433e88010d0625dc136413f95ee12742b48aef0f0e2bac18781f10bd616242c2857b0b06217c09f858510be160c2bd8af7093a15a4577878703e217ac2c48479176e02ec48a84dd195216a426984cf10020a6434185c90b6605440a4826f175a1684101413f979e121c04d891507f2151434784dd060e134c26785cd02a205243e88ca90b52200414c868304de2234215869d027e2d74167415595de2a54577878700b6055c57b8aed052e1274578815507522be44c78569158616c41b884d10d821afc0a8843f0faa10044728c8882ab17ac57b849d0ad216242be8af7093a15a42f581810b161964358879b0432171c57585cd02a9060657c85eb15ee12742b48aef0b12217c57584790b6e173c2bb80bb0d66329c21a81808afb20cc2be858b0cb21ac43cd82190bb6171c57585cd167202d464748338bd6263c57b849d0ad22bbc42f8bcf0136121c2078409061620cc2e883bd07ae2b0c268897f029e270423d483390be136465382d50a7f10d429f429795e22bb40ab8af7093a15a4577805b0af6160c14b83a9075e0ec45e7879b090e137c1f78833122a2baa419c67d0aa50a5e4c7883308f2151414b85b690672f3c24383f9052e151233ec02d006216a226fc21718050a5e26e8bfd194e0a5a043c3af07621e6c57b8569093a02dc3e8808709bd060604d868f1162))) (q (ReplayFast.packedGroup 6 0x13b45ef40918c322b1c4c7837111cd018630c8ac711ce01844c7837080c3018454a8af90d82239c35f8af1087e00c44128aeb069a0bb40e880bd0f0e33442dd85ad16ce2fa4389859919962bdc0a8856909ae08140a8826515e2026c30d87870b7616d42de86090c26065c01d81cd038e0384058815b051a1bc4400823b168e05dc0484205859624f457988b6812311c4581406195f209940488031104a186c3c38cd10b7616b42da85bd0c12184c5b38ac7148e2bac0a588790f360e7c2b482e310be081436080bd0d7e0d3421f81d105da1c4c2cc8ccb19760b2c0a884d70076073407080b102b603f465a83fb0dfa121c03086831155081601882e30ad233442de861b15d621e43cd8787158e1e445b98cdd051a003c01d8205023226b21cfcac70c32186c0188aeb104a1e1c6688af7152615b44d7834d0f221fc43f5885f073e337416f84cb0dfe31ba1a6c6c10d7e10fc16684cb102109be040813084cb18644798c52827723cc4a240918c3209944798787158e2a540488aaf150a26fc4de88390276201c496877e82771e1c4798a95155e2a144de89bf10721902048c03116ce2be42c2871902761b2c1848a9504ca23cc57588250b7616d4304861309060e041378091082a24fc20e8c2684df120c6688033059e02b4026859684cb263c4738031104a2bac13285bb15e233445fb8af3006624f40564201885a0802132c5bb0b6a00c41e8814b0c0502b63c087f4811302244f3408d980e2bda02dca9311922a12018c78719a216ec2d685b50b7a1864304861316ce2b1c575805b10d614ec2a1803111ce2a54655898f18a62f3c5178c83134a02f404686bf017a1b0454a88e715d61e1c01680ad188a2fa44648af9150a099404d8af084cb103c0898a1f11ee10b459c885b0a1e315426d408d84de2d6c04640ad95d6134c26880ad143e026c57841818232060203fc7870fde1ada018c05b0a9e150c29d886b0c32186c5758cd10b7616b42da85bd0c12184c5b38ac719ba0b7c0138031005a239c54a898f18a628bc6418cc300fe1db457c8265102e1db435f88c912b21b0c18583d7079a13d427f89c1014e30e2132caf709a6134460685730a0a2adc0d983dd08be2d3203fcc5319861afc5758787191201844c2811b19aa2fa45b08af902de2afc60484fd0a2a2bac03083fb19ae1afc66940618f0e22a418d828d1002333a02dc83300b6186466885bb0b5a16d42de86090c262d9c56388e7152a263c1b88c1300c2304c30c8ac711ce263c1b880bd19a216ec2de80330596025c57989c880c32bdc1a68149059632e43c38a9511ce0d340a88a39178e134c05e8aeb0e26100457c838119b62bcc030807b00fe0fac3d48cd5051a000c32a87bb04ca27146664cdb95d624f45784cb9997220e2666caf300fe0fac3d487c305aa09d41b24097812e1e8a609c619158e239c30d8aeb131e0dc405e819714661a0c01b8ab103121afc3608a9500b601142dd85ad0b6a16f45b3885f18a6320c66d876d102e2be448b8c1319b223244ac830b0a8a2bc202dc6190c362bac3c38cd10b7616b42da85bd16ce2b1c42f805b11ce18645a8898f0c322bac563885f0b7616d42de8371190602f4666405b91ce20cc54a898f18a62f3c5178cab1906269436080bd0d7e02343cd826f00762ac451980370d06336c3b6881715f2245c12b8c1319b223244ac82731142155c4fc805a99b7217c51786bf017a314c575898f0f0e32244c28cdb0d7e26143608a9510be1e1c5b088c9188a1edc5f4882302de2bc4542827315f214f404d88f70aae16245624cdb99aa046403389c705de03e266acaf719b215a457c84d102a21002137c619158e32e416582ed19110236575808d012e1fcc207868f15e6094c653895313922bdc269856909a20544056807f0f520fec167828d0fe21fac3e181130caa2c143418a4304dd32e630c885f158e28bc35f80bd0d8216ec2de81d111de2bcc3f98cd4906718644738aeb19a216ec2d685b50b7a2d9c65c8cdf0372070c0e8885f15d6065c05b8a33006e314c3b6881710662be46618cd9119225643618cdb07ae0f3407f813099bf21e416580329973186442f88e70b7632e44c78c5319060fe45784cdd8b7a21e466a43dd95d602dc01d8b0316720f7266dc30b106a2d5a66ccaf70ad2130265cccd10b7a186c57588790f361e1c2d685b50c12184c5b38ac7083600cc3e882cb05be00ec01b847b19ae1afc3c88cd3051a158c65c4cd795d61e1c4c28c550a7a22cc3f2828d115202a42b18b3898ab05bc0538b6109a52d6e4c78c53190633325a6caeb007e27045798b4d0f0e2d6c62a4879812e21e266ac0330595333e60c87e50d7e26125adc787169a18fc35b8b5a90271e1c0008b61199e204a5e8c99d16991bd654986f496c31e1c16688c90db2204a37ac8f316c10aee48789170f3e2f4415d87f688631bd42184cd38f0e1e445b9828d015133462dd8cd101d2334c2da898f11ce217c641840901362bc2669c61916a12b562c38ad499a3186447380170022000400a85ad158e2bbc4c78b5110be32246418cd115f22c4404d8af099a306fc0db8787000226fc2b68ccb199f05443394ccd95e2026c1548be7168d332e376881284f31d2413c82d499932bbc54f8bcb1191093e127860a998f17ac5a24cc590be1aba033c07300ce) (q (ReplayFast.packedGroup 6 0x26a46408683147616a40c08a3d00ae14bc5fb8581120a1a9427482bd062519761808328896f0c3c278865705aa2a8c12b423195f217cc04d88010b7a044408586b30d0619bc4d482310e0a13fc0b28a88862720a44ab407b95d6046403d813084b705443d0879f09ce23ba050c6bf0d82094c4648af709462be42f9809b15d625b44ba896515860ce4220843b088a112c435898510721474176825b04c2232c5778bbb09d61ad4292830b176e10545e189210cba0a345bc87c30fde0d945768569035e048408c83130cde13ec1948547096e028433f847b0d3e1d9c58f465d95de2be404d84b50fca197440085bd0222042c3598683151608c235acac315d62bbc5dd8975117622f445f869f096a1f9449e87ff0df229fa34fcaeb15de2bdc57c896d12ea2594561828d16f21f0c3f78aed035e0464337869f15de2bac579807d17ee20942c08a95010e1c2c51c8ccc8d3f197449e823114fe162400486f8835f2bdc2b48aeb0b5204c4079868315e601ec03e84b717ee19bc3ba8825035e1352275cac315d62bbc5dd86bf0d82232457b84a315f217cc04d896d12ea259452b88f70a4a22ec45c88bd118222fc34f8aeb15de2bdc57c85f301362b0c27586550fca1a744008ba30ca216f408886b3046e0c9427682308d3f28e421a830f0d3e1fc43f784e915da1a3c35883fb199a04c234fcaf901362bac56184b50fca312432e8801138204c408586b30d0626a4118465595ee2de43f887ef09d22bb42b48c0c84a72be404d896d12ea25943608ac30672110421d844510d6094c57c85f3088a19541858835176d1956360885a84a720e428e82ed11962bbc06d88f70a4a22fc1298aeb081a2752129cac30d822bbc06d809b15d6123454a893d04a62bcc49283d910122de4414423195f219bc11884db0c630c040b283fa8c0b1a0c340851d18c516f604d8ae68aa3154459b855a8b77159c58445b58ea229ec57c84a30c6116b63a88a7b15f2128c30245a78fde1e1c3ef43e78dba0f9a19ac8c50669168e435839e8b2f25c444142d385a62faa27dcaf909fe2cd427d457386820d0c50a454f85c6134a0dac78715262a02095caf715e6020433789e4825304ac64b81290cdd06ce0da81b301e1150e08c884c8a770fec1248b388a631f845c387dc8a3328c4576879b073d141603e8a0c85a30c1c16844ad95861e1c06f888288e31e1c5498a7c88bf2a44630442d95de1e1c57786e10fde221a206c07d12790fae3708a930f290f862ad8ac6879b1ad45774017802e00441f785eb08110e7e2b58552826b121c23c898081a7034c23c83a915e20a7c5db85b7013600d409a8bc9059d0d56649877b03dd0cd667b8aed19c61dec64342658af6160c59c410f9032043a0edc30b107e10320a3c11f08e2044201bcaf90612289a018c61b00622bb4563803716e62bba01bc0370f0e2bba01bc61b03b6051c0188aed0e0e099414486bf164a00dc360843f1072205452385b50b7a2b1c0a583350c3600c457685b50b7a2b1c0b7853d04722bba19acb5515de1fbc03f87bb0f590a263c7840084cb00c457681db04ca1b5457742659072205c1a6423f95ee0b3c17084c084731e1c459420595d6010408d80f283b72be430d803115da186401b85bb0b6a16f4563898f10be2d4464181db15dd07f63478b17143d076e57580bd0f0e22cc57888010a7a026c0e7c165168d05de4c78af7152228c462285af1401058e24389a1081d056e3f78060828f00dc575885f0b6a16f457882a90eb2026c0ed87e31906263a070caf9059e19bc0b140b19cf2168a057c6fd1009028e4c7837081231e1c256407f8f0e22cc400823a80c30a24577405980fe2bba01bc03115da00dc3f78aee806f2b1c30d8a7711f623f40188aed12e229cc2da85bd0de21f7c29e8b4b02de124c57740338fa20b2c027831a80632bbc5638619006615a457b88e7006226dc4dc8c88806300c441280330ad215ac2b8885f11ce2bdc5498b690dbe0164019856915ee2a4c6688031104a09942b5861910be2b1c30d8aeb11ce1e1c54280610d3e278c5b486e10db20544298853b166e16ec2da8b6719ba0b7c01d80b7006e024457186c30616107428c84fe81230b3441c86490f22121c1468c09188e073c05184fc80b3263c1c24033931e024405e8031104a33442dd85bd11ce02c45fb8af30fe600cc66885bb0c32024405e85bd11ce00c441280b117ee2bcc3f9879b152a245c57586bf0d8201842d685b50c12184c5b3803b015e10b4070865717d223240a38b390af6143c27e84ff02de0c2c02c8b60828f04e457580f902620a1c64d857b03fa143c2d38355028d0386217813915d600ec1fd8201059e04c401b8049066a051c03640af8c360244575803b19a209942dd80bd0b7a239c018882501622fdc57987f30f3601842d685b516ce2b1c3d7812d015e0fec1fe828d01c2200429e831b09da00b45ef40e18b76186c47386bf0f0e2b1c3f28713164a320c1fc8af080670b2c01940af95d61afc36087870cae23243618b6102de08e429e80ab015e22cc0e640b191ce186c0488aeb0d7e02f4360806104ca00c4412878719a216ec2da85bd16ce2b1c43c8abf07c20f6c1e8879b02620fec01984f10596232401d80b10d8603c44c28bbe81632afc57588010a7a2bc40b283fb063600b402482cf047e) (ReplayFast.packedGroup 6 0xd0c1a08a1508921114465820315e6038c173896d12be0d0c1a08009142a112c0c98aed15d61c2459980d515de17740a940e38f26038c575415b94ba1d420a9c6d502b5028602b844b00120a7c2de8441013606441a18341142a11242228589148e293457c85f30142232c10181a903262bb457787870fde11dc0a941a98f26038c575415388aa16fa050caf9034a12ac0b58b15048204dc0558c0a80af0024220809b119a1a0c225819106860d0450a83390892111443581a90f2608b457680570416080c0d7844506860d040048a150896110404d8191089206a43c9820b04060c2c0508589148e233c57c40a1861600242258441013606441168aed0e0e11241a18341142a06a43c9828d119a1a0c5618339088a21ac4578a11133e26944b4896d176e104c57585f70bd617c42f1815313fe028457783150fd229fc3fe86f8835f22c42c48a47035e10b457b422d889611240048343068228540d4879305022baa02bc44b089200241a18341142a06a43c9828d0882026c0c88333067211144358aed0e0e082c10182ed15d62bbc1b0805712ca25b441c89f9050a149202bc78705da026c4668683053e2b0c38489b30996285c3ff87fd15f2291c02b8451143222c44cf895f0bee17ac3548a7f145a1be2105c0e315d506a61a18341001228541998445089621ac0d281a903262c2c1018aed05ce2bcc57588e716662bbc3c387ef06c2263c54a863f13f2095436a881713f620e433a88ee835f2be424a81a502d62c543ba84bb09b5035606a8b3315e62bbc54a88ee80af268430f868301361f02004c44108761114225886b1586002402b8af90be6239c291809b035e07b44e1879115de0a345b987eb0fe224d45758aed04162bac561848d15f2239c49a85f31112263c04d81630a461c5411683d507a2307420f8b4319b22e2c3518b96845b1c543898a95158622244d288e7131e148c653822d152a070c40b88ef122e27cc4a98594845b26141af89630d5612942fc86ac841714c44008b4702ca2f14064823709b602ac2a38533039906be0048ac3045a2bbc105828d0672015c57c85f3088a2b0c43580091112239c4c7809b02c611042918bb706020c2c4d2844b0f0e2dcc3f587f1152a24d45758aed035e2bcc3338bf715fa2bdc41289530ad2196c5ea8501148608c20d7caeb087611142258203035e03d2116cc1915dd082e146805715f217cc2228ac310d6002444488e70136058c2918bb7060210ec22583d704062bbc5b98aeb01ea2bb40d7c10107f5015e4738057135e2bdc0048ac310d6112c222844908820ce44de80a115de2dcc576856915d62e9c2518a47131e148c2c08a950bd6270c2db8a5d194e32a44008531133a26142ac86a3010e20945fb405780ae23ec3b640578672291c0048ac308821114225886b00ae23f44b4898501420fa43ff87fd0136181427184510b9e22ec45e85f70bd62a0437c8aee80af015c57540a18f0e2bba03dc8bd0a02164c26682bf1509015e0048ac300f606bc28e879104160b9c465805717062e1438b8aed08e62bbc2228ac3128608b43f587f115860ce4435825301362b0c4a1833908821114225886b1342267c0508bc10d06287c0ae81450f4a270c4ea4253931214944c688bd0141015e10582e7119606fc56181af0a3a250c19c8a4708821114225886b14ce20043ff87fd18ca026c02b868309c62f044d0899f168e057429e8aef13862fca118c8b10d06026c50f422d861620fc5db420b958606bc28e80090f220ce45238441088a112c43589850fba1ff404d80570c0a138c5e08aef133e1fc42c980da835f0ce452380091586111443587150d022bbc3c3853118322eec3f889430ffe173c5e98bc1133e028637c8c6e80f72b0c222807b061620fc5db89430f0e2bba03dc5390a9a0ce452380091586110421d8445089601ec38a86710e122f4c02389a101421e1c57740a181362bb44a18c2f0d0d01ee561834300f60b9c250866b15ee146c546407b80122b0c28e87910672291c220844b10d6261416687dd0dda1ff404d860515de138c5e089350fe2267c2c987b4801300244ba876d0896110404d896d06720024523844515861b044ba86bf087e015c271868302160aa4400886b0a4a22f445d89851072147437687e50eae09ec57780db03c2164a02bc8371742173a004caef10d6112c220896d15d6094c25186bf0d82232457b80a1052208c419c8525117e230445c828f15f2026c4ba896515861124222823915da15a400487170ab226a434185a9021612dc0c08b5f15f217cc167866f0cba05ac0b284ed045a080c1928bf880131e1c435844b088225b4575825309461afc36088c915ee0284148823115861f94561878717760ce4435896d04a602841488525117e22f445c88bb051e074435f86c111922bdc2518af915d625d44b283430682110421d8449088a112c1468b790fe21fbc576856900ae1afc36088c915ee1fbc576856916f22b0c3c38bbb117e22f445c88bb09462be42f9896d12ea25940d7816f00f619bc12d832900120c0452b8655059e28e410540098f0e2bdc57c866f0652136c1808589059e002418784f10df228e416a41af8d7e1b044648af70fde2bb42b487c316f20a343c384a315f22bac4ba8965035e0464337825b09d61ad202bc8cb0f36137c0a48559038e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc207fc6bf004a2be4360895b0fb62bbc2b684ab15d62c3457840c3800220e40128af9018615b457740c38966009457c8af7148e2bbc16e856900021f4c05e87cd0fae064c35f86c110722bac376848b05020d94341843f02962bc422e8813081a17ec10485d50ba6121459c40258a5e1f5c35f86c10186009400084a9060e0b3407f85f315e103fe660847b15e20a7c04d8aef02ca032465d8328804b099c10e8aeb050214bc05e8193004a11ec07f8a3300762d0445440ff8a5e00941338aeb0d8202f41a18abf181208bc24384670a7e0f0a012c0c30202099c10e8aeb050202f40c98a3300760094454811d023e040c07f88090836079c2f98af083cf0bac1358bc882031b0435f87db119214fc16582ed02022d2c0f343438be62bc2175c19306862d942c182ea8687064c2aa84bb0cd10bae334855284cf030c36086bf0fb623ac1cb88c9189e2bba061c21d15d60a0429787d30f8e02f457b8569092a1264278826707320ee409580c307760f24046811905d60b2a133c0bd043a2bac25982810f9a1f5c0c9839504ce09ac28283430a8e2afa1a1caeb15ee15a424a84f109320fec454831b00761a0c1a184b4872b2bdc10e849515410d0e0b7844a85d700ec454421d8a5e02f43ed86c115d60a0429c82eb15ee1254278847b0686186c2f383970a662344660822f043a0f121a1c2eb15ee125429c834310d614bc3e980bd0fb60e6c1ca854c873721ac2a684f115ee2bac140839907720e6a2a6caef11ce16044c789870bee121c60645478be62bc21e2caeb10d60fec16788a9183a009c56883c385960bb426543b985c60ee411740c395d6030c098811912d50e6e1e283c3004e023416542eb832614e41cd85470c360baa2a3c7db0d7e1b043e984a48a7f2bac03c8af08737162436086bf0fb61f5c464886b0a5e1f4c3e3839b15d62c34578439b95de2a4c62785f50736132c57886d9033a0a7c04d88870d3a1b9c21a865108f6237a29ccaeb0ad22bdc36086bf0fa61f6c5788b0d094914ce2f38397157d13a61cb8a7a86870e4c23c8c1d0a5e1f4c3ed897509d22bac4ba86c10d7e11e41a18341072614bc3e987db119226ec60481e70a0a040446544e995ee15a424a8c0d09d20f220f3c35703cd14be05e8aeb05022d7c5f0452391da2e2a28ec8c91526096a28dc4350a49144622b822e879313c41e444f595f212542c38a6f0ca603841fd84eb80960c6a274c5f70bad06261a18188897712143bc44b395e212cc3e987db032612ec135821315f21afc36088e717162bdc266c569184112ee259896115f112ce05e84b30c362bc4109868915d512de2bf858d160512d616584a118ad12ce57786bf0d8210fc4ea44b195ee0b7433944ab9696313a252c8e71715119643988b488bb1b342498a0688971d3c2c48a4717ba2be2224c98f080d10ee1858bfa88272be424a8aa887eb1c3c4b743db8612120c20a43c995ee0b3c337854e866b2bb44b8872085e7161c175c4a70ab1093648b824d0c6509be57b856909e108be57583fb04de0b3a106c4cb1285079e6278aee83bf2bb40a781e70399072e57c8309114d05661c6833481bb2b841f28aec81b30c240d4409991ce129c57c84a3136a0264473849d15ee2b0c2538af9191215b4577409991ce036442f809881b3239c259849d15ee1704465898f186a2bc2060c43508a1026606c84b30962030424e8af70b86170401884131336115c5da8af30f46026457840d9896612c406085c10062239c20984591336127457b88230876115c4cd849d15ee208c548825708ba116425984b10182129c57c85c3094600c406c822f008e266c4118257161619b406e851111850376576899b10460a0413e81df04e6011c41181c7039202a40a880dd0cc61e241fa888b11221554504815702b20f6c12b82eb05aa0bcc10681ca845f127457b899b08ae2ed425984b105960b7c2538af909462bb43cd8aef079215b44da822e8793115c4cd849d15ee208c5488257094611745768273176a129c57c8aef0ada1a8c3c382cd08922a441e489df15862a12224c7f70e362b0c60c443b9136127457b899b08ae208c54882570946129c57c8aef142610d2209c479089d036657b8a310cf20362206c683053e042a1f5c0310cc90dde1bb8d0906760cfc6728ce3167a342a1d2cac30c4d0e3e3698af686bf06dc665433d871e0c9642b8c8e862b27d457641d583aa14fa189c3eb15ed0bd65618a2e857f282c57c428993622ff2087c9b1021d0a1646e8b9284f7119446d425b95022e7c53d4253874a1032120c7130511022605a80888463020465f422d946e0bd2105c8ed0ed9080e19e8ab0835f210c0f741a98be6102a0adcaf9094e1c2a093c0fb024e13d206ac04701e1032e57c85f30ca502862fb85eb1885015e4de8af880132bac1a18341001228542248aef00ae0a343f7880d171a032a02bc44508820ce405080090136233434180d509c6038c02b88bf06860d0450a844b15de1e1c0ad86c10d7e25944ba82cd05da232c1018b330b7e2bcc25a879d07b1056e06a8ac310d62222071c30b106e20d42a28af881ab015c45e88bb0012026c14f8ac306860d0450a8449134a257c4b4896d01aa20341468aeb05022bb45778787189226cc21a87fd142e10b437c8af915ee056c12a40d58012112c220809b0322) (q (ReplayFast.packedGroup 6 0x3a45db85d70811071e412808681132bc45348a6514d62e9c4858aef04a60f1200acaaf05da009c0cb83ef15e229ac0df8ba703a20d7c0a886ed0ad217dc534809b01d62bbc2b686d115e20864557809b15de094c044880f093a29a452d8ba70bee03ec41284d5002a0ccc5e78a47090e058c3c28ca7061613942c8401584322bbc04482530136291c00a84330b6e0eec2728ca70b21005600a8369198d005600a8345179e0d2424383110f0a139418640fb95e622da075c2ed032e0fbc465879b01f610242438bce804f2bc45868a6b037e2e9c0e8835f02a215a424e803114ca29a438982ed0136296c2a98559004e16645774027838e16cc10c8aef0ada13440758026838f054424e803105da026c19e8087104a03ac01383b1101e2bcc45b402791960b2c013802d179e071c177848a8baf121c5e7415382a62bba0a5caf1053e052c11d45d580622b1c4b945d381720a7c3ea45cf817207021b0caed15061c1c3f7836105aa19e4257868b02a215ac26845c7808e0114390415d875205722e1c7e516ee1f9a2e0c56903161dd203ecaf300fa2fdc57742959362206c14a89b48b3f217c1964595806229722aac9d307090a2642f88fb0511015602a805f0b51153e01884a70b8d15366468c59160221022a4c6a309b5151e0c582f2841b083422f453f802a004c63e44a18942272a29ccb9111c914be4ea8ba70b0114a657c81650a120ca228ac2330e1a2d2a287c5990e120b3219acaed037206c45188677066914161ce862503b90e6e199839a8a0711e408844f19cda252c737408d974a023c046401d803a0bf40c644dd95e217a4342411781722bc414f8213198e026c2f5848305fa2f240358117059d136e26d808687230ab41c841178236013408b44db904a243a1f6c18b09460fb42b48af7135e30ca269ccf70ef6103a258cb07192912ae0048c5e86f31a0c1bc84e28953141c28483fb08f20c6c4e38b9a893315ec2c18b0289272bdc24a865a8917121c3f1415982b21cc2239c0b915d501ae578809300d608ea233cc5115ed119600b88d886bb31dc5758ab906b902464d7809085ff2be417f850709f51176437887116023852226c5e7181d005e241809b0606005a17cc2f917d604e43d7444b871a1ba2219c3a9176d10962b8855685730ae439d4419884a31aa207ccff1925100618e8bce87ff1b1c57843c980120a6a1e2c2ed0926067436682cb15da054425843c3952617cc57c89af06d90eee1d485ce85432abc4708a8485270a4c1508b0287732ebc57b43a38e0e1c5c5ee8aec8737188456f427788b609da1cac801046d04be23c8be281fb03f423d8287025e2f821c0c299197907ee46e89168107286c5108b0480d701ac041840e821310645b581fa820b04140848b5686db17dc2f58a8086cb2bbc3c3869c80f70b34322807a86af1b84395421d894629e456188f304390d3669886c8868716242ac433d8ba20e5c2f585c685ef02e457542d785ae0bda0ffc0dd1a621cc41c681af0c7a2bbc415833d105e1b8c00281fe864f2bb43f784ee85d72bbc3f783cc85c70e04287851516710b766858d091aae356441787bf0c510ae65c7889684fb1b8419a42678546067c05c828304f908ce47d88fd12e212b2117c16509f9087649a8af8818720bc061421b91ce251a106c4a3135e18ea104c5f31625079e57c857b0a0613ea0e4c021045d06ce57c8585094e1c620c6c39708f610520b4c80106da2bc20aec5e70865052618e8c88827705a426d41338cee2ec2095c5670edd04064d78c4e81871b8c5788003186e0b3a057c1b10c8a0fd2046c075046d01861418634804b1b04578808d00c2009429787d30f8e02f43ed86bf11e626845758467015e147457740af95d62be40c98af70ad21254278822f00420b8c28383c90256139c2ea85d3026206cc132855909f6185c09985351671029e4648c4e811b2bc45868aea80f723d40874061804a1f4c030861b0d7e1b0407f406195d600943ed806108ae266c28b406181862bdc057849d0ba215a429780bd0326018410d8c570292023427382e3014e08ba030c0bd15d60a0405780c3004a2bdc03d85690fa61f1c3eb87db0326018441282dd15de040416f803b03921afc09d410187460b2c1ab832704fa19941198af080c32bdc24e85d10ad22abc2688aef02a2036c480806081ff10fc53c40c3804a1f4c3ed86f515dd02be03d80250fa629e203dc9bd137e20e2012c0c3004a2be429787d3017a1f6c0c986bf0d822bac07f8af70ad210fc5788079031a09ac05786c1004a2be435f8101087e1f4c57580ff15ee06341358aef089a1f6c3eb87cd09662bc414f814b0ad20a0429780bd040600ec4548a4708e604640e4883916962c94106834d106e29ec48586bb104a167c547852900f6152426940af8596128425a82ed02ba20e45a5820d08f6242c046882507721914057418d95d61f5c3e980250d7e1b0407f8af715e201e457c843f0ad2030c0c68a1515de00ec0e4802515f204043e68aeb0fb61f5c3e984b30d7e1b0407f8af715e201e4061818d041e02b42398a47087e2bbc2268a15053e15a405e883916962c941a6883714f62a3c03d88cb005a3194243846510cd072637684010926137203dcaf9148e00ec21f819314661a0c6028aad07fe0ae403d85610ed60722080caeb161a) (ReplayFast.packedGroup 6 0x79c241804d0136017c19b87c515d5017e1bd805f0712015408680bd05320ab42fd80779586217c517407384261652031c4950b0a0cac2dd40298052120c03180bd15d60dbc0c04063805221ac068898f1586164a014c48300520ab40318065817a271c575406395f200a42f980d10b0a0e444738ac7131e0dc2014caf901a2161418484950bbe079c014806300e601dc211842b0aca0f842ad817d02f603d405e898f11ce0dc2031caf90b0a1254032809315f20c240148585092a177c2b4856515da049457585d315de1fbc031848316ee02f40888801047101961f08aeb15f216142f980d10126120c184841511ce036424a81cb1592046457780b305260fbc33d8a95124a24ac4c7891313062bcc05e80650c1502ce08c848301262be42c28495039617cc564849f04621f44032c2290221018e5618c188053120c068809315f217cc18484950b8a16140e583bf0246091414c810d0052018c24183bf0246024c14c810d005203440ca8af90be60c2424a85c50b0a072c20e80b311ce0fbc03282cb01da07cc17d84950ad212e425e8aef152a13641b041f38ab62c241d2862d0a86088410f40b395f212542c2841d01262be418484830be6102446e842f039602cc57c8305104a241457740b38fa22baa031c0d9082a02cc47383ef00c62bcc52c82cb01da11d42b484b9097a263c0f9827515dd11d60ca855b16120e9431685430442087a068c09315f217cc2c28309092a177c0e581e7067211d423f85fd08ea108c092841501a20d8a2fec5fb077e02ec57545fb8aca2c0c307855a81a303445984481904a2412149c48300a216a405b8aea85070a0c4ff829309021de22fcc8cb0c0d178e4658aa089d7046c275438b8716324c3538b3f089508fe32b823e8bbb34c41e48d4518f1176e00a8c188baf324c56983228b8b2be42c284fa884328c450241e983d62cb40f58421084e07a22dcca9f12210dd657888d9112909c649d837504e1137610b84dc8a7f2bb4518853e8b3f1c9c576459392fe239a2c8c7771505150e14c8245011e08ea1c8c485072114fe33b81ee8a47121c4d0844c8a1f208c4c7889c88e3186404b42c99342167a163c5710bf90b1624384790efd0b062fb85e908e1024656082c7058a0b04164859301210c8e1918c930d4e2cfc0bc44e5896a33fc35384d319ca05e2268c38d18f61dec67241af8c8606ba25dc3ab0776216458384d081fb03f45754199896a066225bce2d150d12c6716869688bb2c8422e44259642385a1f2c7fb08b90ede6b183b68793358c635437786ee34f21e2c3771a7d002e1bb800a86770cec69e43bb867634fa1d5c33b0015037606e872c871b037469d438b871a1c721a6c38d10a50c8e191871c869315ac2c4855a865f28c4197430d96a60c32192c3250699068e0d1838a830718741a44109830604221bccaf115f20324117436d864a1b221aec7070ffa1fb43f441538f1e054a1abcaf101362d2204bc393012d0d562a18aea854b0a9425d41d5953a16e20dbc1c30a4502be0db80ae83a7074c0ea40ef81de2baa1a9c58906f10d461d5853e834335ac1c6885306760db41aa81a0865f1b844a08823153e276a14bc70715060d5a087c86311e2043a13ec85f15b506861dd81a084bf186414b41ef95da1fbc13e41e388f2327a02bc057071a214c19d8d6b18ce0db41e28355034106be42c84b083430cbc1f28c9480af068425b81ef0172188431286170c221e1c3f7825f00ae21ac5a7834f06a20d4c07980f115e628bc25186c10d7e10fc4648af905c6279202bc1a106ba188459d84b703de06bc25184b315e22b5402b8ad5084a2be40f1885f0a1e19242438c9e835f07bc1c688530676338c0d783bb0ef635141f283cf076e30ac2be863686bb33dc1bb81ef18ee0c8c42984d307760d741e4869918ee0c8c42984d30c7906860f784b709ca0684671833f067631dc19181af1a7e0eec3bd8b07079e30b42be86368343128c0c38c3f03420cc45f844e599ee0ddc0f78c770646214c26983bb1a7e2c1c1e7835d1859134664a832e896f07bc25b8af1161a275225bcd310c8631dc1918853067634f442c877b19c606bc58383cf076e18f42be8636896312c419743e59a7e2c1a0f7cc771572339419f833b064607bc1dd8aed18ce0f9431e83c90d3112d61918852879334fc69d89ea878b002c42c8d311a790eee0058d3f10b10db663b8ab903310bfe57c849505fd0da61b685f315350d7e2c485870e9d052e2ed814a86930ea4594433d979a2bb2188c99b01e90c364e1875a85df1c1c38b89cb15d909d654a854106c109065778aed0fde1b6c3d682750e51071e0ef83fa829712dc2b28558802b005435f86c1087e28d457740fb8f3612d204bc45707910076011801c802b0054575405380a6322a00ac0151072025a075c30f00360b5441485c480ff2bc404d814b00fd03a63ab87550d0605a204bca69174e26d2044caf101360a7c1ff8b4680930ea43584015802a2bdc12086d915dd005600a8aed0b322bba013c2cf07f601242d44015817a29a438982ed15e2296c5d38031093a15a43768027032e0fbc04480e90432025c577870d002a03ec0e3855a81d317dc5578a690e261bb4013819701120bb41f78569093a00c4578809b14b62e9c0758aef0ab61c340438825013622dc579893d0f36))) (q (ReplayFast.packedGroup 6 0x294c0f240bf80162164698837680970e9c27887730cf222fc323404984362bc4575846d15f2012c561878715e22bac04d82a915f22bdc024852f11ce028401880150956127442f80bf12fa1bdc08a848b03b21d62025cac30f0e037c57883c3135e1b84549809b05520a2412a80150b2e300c1dc885f15861fbc578809b05521e1c5758031002a025c119897d058a122c1038cc300960b3c0b0869c84ab075442f8a3115861e1c1e189af0dc22a4c3f78101036a08cc28a8aab12ce05bc4f089ef13da08dc4ed88b50d3a207c34d416182c2193a024cac304362bc45758af90f0e217c0248af115d62be41b74049952a14bc47380a10092263c018801501322f9c1878255017e028c4e1839f0d5d0dbe56187870a5e239c4c78031002a025c1b8421b95f21024576821b15d61e1c5788af90812104210dcac30f0e086c00a803111ce26bc5498af115d6217c3db8c45131e208c04c836f04e6002447f44119586086c0188015012e0dba204caed15d6062c57b81df15f201265788aeb10be2b0c3c3852f11ce263c0508015009225fa0bacdf51c121c8c0ba4407931e3312027c3b111ce013a0eacabd03a909ee2b7827a87d723642ca43e1917220b44584145830a2ba20a1c2cb0cd605140a140218042007c00c8aeb017614421efc50111bd013e5e784870916013c58841719c1205fc0b841f383e614b21d6c3a9075a25ca0edc1db17c90efe22888b1090e3272092c0bb024904ee57c849b02750ee647384e8856737fc70882b2874b1c8c56742ad872611e460441a3855a062c57687ef0f0e1d340d1433794620cdc57c4387880a0e1a19bc42109c2142c24a883a865f2be46108495097a20ea179c8f90a3905c63918170855b06ec5788aeb15862a4c3c38683193e1d1c39f8681033a132c2d6880b107207ca0f5cc0311ce2b6425241e5953e1fbc37082eb0e920cba0ddc1bb15da1fbc57883bf042607b4383874d0b8506ee0dd8af912122bac578868303c6327c2438bcf11d20cda0ddc18b077e2bc4154821704321a0c0b685470bf2079442f898f037607ac4118a9f03160bcc1db83a50ad21b641dc41eb95da062c57c82ad05e60edc39f81ea874b208c0c582ad05e60edc1d2889d114a10020f5caed10be263c41183a5113a22943a3819d080107564c981d48117022c0f541e58b0e062c0f2432f92b60cba1edc98f03f50efe57883bf12c22be4575868310be327c24382890c920cda1dfcaeb0d06078c57843b78ad60bca1d2c1f7131e10da1c4c4350f710e1e35188e315f90ac654f882313a6263c46e89d107be257213cc789056209e211ec23d14e10dee5578bda86df217c17a4361996e17721a8c54d1c990d3e67f85d682cf059c46582a4866f1a044244311890e28fa186c78715861bd2177cc7b05dd0c1664684b685ff238452442ef9a8a35341db8d3118f10ab62538700854b127454c41b5935e06d2150c59d1e1e1b12149caf90a12125c0b285e9065104e61098bc8825b04b409c817c81b30d3c0ab86f680bb217406c4043808601742d4428391ce2a1213ac77b18f61dec6b58d451a9a17720aac1510679043646e85d8805f069c578819715da2bac04d8717005600bc0aa88e715de0434400848b179d05565618af115de1e1c0aa426388f23192122caf90b0a0bfa11dc48708f22f3a0c7c7431cb23982007c013001e063c2504231900208ea110c47b0726105210fc0150ea1009e05b802683bf2bb42b481de840f121c4d0809b0d1d03e6575838701f20c44023840683e721ac243844112f907062c7855083072bac55c8c6718ee35ac576877b19c63514367417d88162d64208415d872e0faa086cac30471038e086815d0ba2205c4738aeb15de16cc551885d04162be4000898f194a095c579835102fa1e6c3c38af1161a137c46580e3059505f657689f9086a045a0aec15d15e105ee26287e4824715a4091415d8062082c57c815d03da0ea4253800103060c3446c821901c72bbc1d4820b15f200c4000817b01c62bbc38b879b005e00ac5768ac302a9038e56e856915da1c1c5618b73017a11e40aa80e312da0d4a0bdcaef04162be425380310aa230f42ff8aed005e00ac56181558fde1f944008aa6824b11e43be4123832e2b7208bcaed0fde3122086c25f15d5034e578821301a60a7c23c806a821728c455940ed9bfe1bba074c3991821039e2f882a481b3206446340d18716134c67240b3861217cc2418c168127026c1ed407f99ee139203ac47d0381014e01480530c4a186c473897315dd017e04d803480a700a4577805303da084c297405395de00a402987d3016614ba029c05f0946014c17788e715de11cc0148ac30e6625cc2f58a95012606940d3819304c6055457685c915d601d404d807f0b122c740a389991612039c2b2409380be128c049805300be128c4738ac30e6600a43178aef12e617ac54a82ef00e9024e4e68aec80eb1fbc239848301360a7c5e4810b006a2c7435d823b0d0601d4074874f059e1d7c3e5800517461eac541405388e6014a02fcaef13aa12742f58a9508e600a4561878701260a84575805f0ba6120c04d829f002e045c5e482cf028e0ec417e8b0b0816081c3c9842716fe0a0a059c0150051024e3c38ac311ce14bc00a873280bf120c2e7402995f20c2424a85c5005219bc2c285df0396) (q (ReplayFast.packedGroup 6 0x38640085c28073186424e80bb0316059c2bb85c101c202541da821901f6163401c8b3883bf38243918876819729bc06541db95da0c545b8824083b31f2444941c19cce39f20dece65110106ee7328e7c836f0eac42c400b801621620dacf3b1145068e79d8850833f3cec427419b95e614320ccca11077d065630181da83131fbc14b4187801a1c7a046c08d15e105b649b8270825304a457b413982722bc20b0c1b10a7d04260ca810882b7182413d414b8be20e420a2c4dd15e1037609280dc828706e40db40af8d8202ba092c38b0719032e04d80cb024903ee23c8b1a81f30664649408b8b4a21f2024c0f9009200cc30c87870c462a4c12d89af15f2128c578808b15e203e402480330c321e1c3118a9304b626bc57c84a30c1e185457687ef0dc20cd41798a7f0bee03ec41d413b9192119a09bc33d042a212a094c821144a144a024c04900661e1c10e803301f22bc409480490f0e2a5c0458af8809300cc07c8af1153e04a441180490312129c0d1866b04a62be424e84a3142604dc173818b13422aec41f8a9f09c61624618889f071e0ac209bc4a715f221ac19c89a108a222fc20283da809300cc09b8129037601240c5883f09ee217c4d081c1115504de024812913562be2024c0f900660ce402481bb107e268452384e281cb0394088404981f204a457c83410312161c578816d0bd204dc024412982522bb437087ef066a2bc40198787152e332457c803311c21b8454f82c1066d04a65768a3110461b8454f8129094612743314129806604a414a813a82532bb45788707025104ee57686e10fde0cd43c18a3102c104a65768a310fde1b8410a8af90b0e12441858a9f02b6208c01987870e920c541e9810102820e22080c2150e920c5416a40f980662d42073c0bd0fa9030614680f8814720e444140a19342217c060404f8f0e1472024caf1055217a40b6818b0b0e0dd446c808f012a08f40a181bc806700cc02484a70f0e128c561848c80931e1c57c80330a5e026457540338092013c01987ef0dc22bac54980e70b0e02e40508af1053a05b42f9813706ca2bc4275809b0289028607385871586013c01980a3014201240cf89af0202039c0248af1053a05b4109837c820306d44f183130ad61562073caf9006602844e740cd915a2e64458403395861e1c0668af915da028c0278049033e0a8c5758281030e2bc41e18c85120620ec108820f142a0c04019803b188e0fea066caed15e21e1c0248aeb161a14ba051c04904d6028c4b08af88147013c024861b0c4a040447340a1809e01240cf80cd01422be457885f3065d0286561804f153e1e1c4d782830142012457880cd15d60bdc0cf856909661d9405182f481432bb43f786e108420cd44f08601014103360668049009e189430d862111ce313c0838787137220e40f540cd809e01240cf8af10f0e2a4c0668ac306d20cbc027804915e201cc08081b511fa23ec094897100922bc4029804f0dc2033442f89af15261e1c0ea8a31027625c402786e10fde01245788aab019a2a4c3c38053033e15a425983430d3a068c22a83f501ce22c209dc53f03de2ecc0d189ed13de2784458887513b504a60248af10f0e033442f804f152626bc1dc836900a62bac0cf8aed03be15a41408343099e11ec0d1809b03b50336027804915e22a4c3c38aeb00f20a74312826b0c2e18441b480cd00922bc40398625009e040447340cd95f2321441d85870252033401940e793de2eca070c55f0afe1562066caf90276131c0cd40a38c421a242b98aa081432a541058bcb0599013e0248af1053a2bdc17b8aeb09d6026c050804f0f0e005429740a195f2032c2c385f301c229bc3598125090e239c5e7404f95860124578829d0f0e2bdc17b8aeb0142217c06680490146217c3c38af11586013c14e809b05ee2bac0a3819f0a5e084c3c9826704fe0124578821315ee067c51783ad0295033657c84f510761acc0ec8cb281472b0c47380490c42028a027c58d01cd0126024804f0946129c4ea404f809e239c578809b019a01240b685870be604dc56182a915d60de41fd8bcf0146121c05e8b88838f0e4c0048ab481f70aa404d80bb03c9013e0278af1019a01242f98a9501f6128c24a8af70dc20cda07dc04f038e1b840668af1009217cc07d8a950fde0cd4664833683cb11e41718110838f033457880490be620ec5758af70176076207dca95009e033457880490be603ec251849515ee1b8419b40fb819a2bc4024808b15d5013e561804e811717cc154809b0176140c23f818b0b0e20ec3ba856f05c5013e07d81e5038e0334578804902da17cc15f830b15c6161c2538137107600c4576818b076e2bac42f809b0552321441188e705ea308c5e780bd05da26e42438691009e022c23341e581f6071c3c388e708be202c4dc8c8881f72bc400481c715da062c024878701f62bc457580bb055211e4359809b0a06012423f8aed031603342f9860f088e0b8c35881e9107614dc0e680ab15d103ee1f6860708bd022e24a8aed031605b446c875b01f6022c25f41d9855212a20e3c04915ee2bb40c584cd019a2bc457b885f009217cc24a865315d6161c537809b024a2bb40c58569038e0aa4473898f05ea320c05e8110819b2b0c3c381d915e201240b68787019a14ba0ecc52f11ce00540514161879a) (ReplayFast.packedGroup 6 0xa7c1be816f033a17a41ff8ac30096091c12880690ace15ac0af804910aa07e45eb40698806129c30d80b915ba2c240d3825d161615ec2c184ed07de0be4230806880932bb43f78707009615ac2cf85c7150603bc002811b07f606145de403395da1fbc3838af90f0e2b0c0258a9511ce19ec49a85f70066018c195858515ee2c24370856b0b3e2bc43b185d3028209ac094810080672bc457c82b516a200e404d8aed053e3964025805719ee338c19f877b081e0f1463b81790546319c17781df1586239c33d85f70f0e24d454a80b915723a0c019804901360a7c5f78af70ace02e411980ab042a2f3a024ce4302e20acc5e784770196121c4d28a1d00922db215ac8e713aa1e1c13389b918450aae4ea87ef0dc23322079cad101e509ae57c8a4b0b8a05944fe41478136051a11ecaf301a908ce03c82d91615032e0658af8842b121c046410b8dae042a107c82504ad07d64dc848e83af07d40eb866113d2043472c410b8dc22a54601810a809327a4206804881973bac06540d78eae1d543e686830622035a030c4690aea183403041bb8a4a09ac4584141823605020ccce591c8608540dd41958d1e24520a0c0410706172a04cc33105a1012e561804b11ce065457b81411806208c57681930332219432280a71192119c30d80990b450666578804b032a05045768af71806239c56182f50d822c34053419595e2014c57882f70f0e012c4738a95131e2b0c01c885f179e0dc4243821f0f8e1f343eb809b053e1acc5f18af9143a103424a85f30cde05dc2c4835f02de0ca44a88cb082ef2be43378495082618c427d414182ee2bda025c04b15860d2a099c0d119ee2cac11e40899342217c4c788dd130d012e5618af10096022457b80730f0e0d82056ccf7056a08ca044c04b15e201e45618133152626bc3c3856d04ce313c41c83c30772132c0b088650e2a0a040c980b9053e026c0448a470e121a04338819516860664023847b10ea21fc5e28c5c811302e424180ad041e0222056cb45060602b2099caf1161a012c5768af100e6273a025cac310be012c0128a2e809705045788373069a00e467b804b036e1c8c7048df51d062bb4671877b09a6112c151886d10ee31dc55c813315ee3b541778c2906ce319c019413395860504576885f1462263c47381330a1e28bc4c388a115c62ee45c586be82832bc45868af100e62bdc57c8213072e17cc2a78aa310be2bb43708a3101720aac3f784ef0cf20d5c044848702821efc34a437395e202cc57c40cb95ee3b542a580ca847b08f45658c68856b2ae40ac42ab961a045a0bbcc0302ed04364c7810c8367263c351891882830b5440f82ab0a26050415a81b30a490dbe54f898f1046247a1b3caf91dd600a42a583671c12297a1b4c43b0a510d9e72c8305037a032c5b6825b0376390c63941c19cb217b463640cb964e032a0bbc8e70dae19140bb418f97b2063c0e0436191ce25221a8c621012d0d3e33c869284f32bdc37084ef146219e413c434b931e145a1a4c7cf0cf50d0e24e8b6e819730ec0ec80ca816333dc67280b115d9068e704817f0645032e17381a30195062e173819e81632c3c0588e6d1cde2954422895515ca062a1a0cb6d066f30ec17343358ab2239c26d400b8096002a197c3c50015012e02583c485e70bcc1e2432593d21d0a191c72305610c4e7048c7506250afe076835085530aa444c82be862b0c2c0be41e39c12078a019c325006633da16ec1cb07dd03e61a680f907762c1c6a283a1047a0bbc16e85a086271c8c18242d1875e0b42025c34d00960342179c07f096a0d3a0d1cf0703450b9e783846a858b37fc21241b59e1e06d2160cf0f0dc906f623781bc857f12c40de42b38b4a06f2158c46f10f50aa6258887c824b04944f542a398f627aa0f5c54d096d06e66468e4e81ab0354575418b8696076a050c2a30141061e39e81ea822b186c08a40198032062a009c013030d05860dc81608213107408442a381f2134214ec3cf03bd0a5e0d781de84f7179c291844d08f6120c37e88aa84432a24110421796160f0208ac4a704f500be10c82170806129c57b8115005e23641f782d0852b15c43cd8adc85072fbc165427f8eba1d842c840f981f2034213dc32b0ab902ae5788165019202ac11b408d95e2026c2f98b5700be2ffc180827b059e0e64251808d080613b42ab427b8bea0ee46044271841e08442f1426b8d060c42133cac302e9096e72c85ed13d109562c284950aa107fe0ff8a2b064909065488744847f0d9c1b98556847b04946a64233907a0b7436740a186c21dec16e8ce50141087655184d6843726141f442159cc21c8c63841f180620fda0f7caf5082907ae1a487370d1507263cd81c883d311e40f841e3856639320edce09074903461a680d082eb23ec4054167878a2c1a074c2cb01d2313206ece4302e9032e0cf8504815702ac27340618b9a0182050c0dd1829012e0b3838a80932fb402540398066237406581e90066012457b8af103d600cc4d0804915ee23745e7861915e2032c01c8abb0fde20fc0f180090f0e025c54a868306a61504050871103b507ae576803916a107a65618972819700cc5a8804915ee2be42c3849501962bc20f2caf70af208fa03ac0bb00e9072656389ca8317007c0e4416795a6103a07dc6d5107103e61918ad301f1)))) (q (q (ReplayFast.packedGroup 6 0x20e561878715da05843f785a704f21afc4644045808a020c0148af681072be40228585094e2be42f488010d96120c04d80510f660c240e583ef009a29440c688dd153e3112022cb510136268457c84a710020ea430c80090176098c23c847f0536025c0a389c70a062b9c22d811d11ba2a5402288dd0a821ffc3fe81d50105011657b8177008a15ec1a983e312421202063c61907660a92022c8dd0a82217c4d08117086a149441a80448107208c46e885f134217946138501086224dc0b68a431452200c041832c818b0a3407040b9930e245c15e864c811b004c046823881571e1c56180df01fe1afc5b940a187620ebc14a879b09be100a039c25b00e502660da8c3b0316024204ac0bb0cb101ae241809b100208c429e87b300d602940a64091873a2b1c0ee408d90021f5203cc013007233dc6128ab918ee35ac69880a080e7297c0cc4071813620040e7853c80df1544091815705b61324034c8d90a9d018e561806280cb02f409840638f0e176c1b0405180a202dc0b440618d021d045b04059927a02540724053931e23cc41c827c809705443a4404995f21424117403d8d06288a012c2b912be10ea009c02515e22c34576803d15e2004c02989ce802700f45768599004a00543c38af10026082c08b8709059a0124039878715da1fbc57b8a93135e09e2024ca9511ce1a8c4eb8afd00920ea42f580d28093291c41f8387123619fc271403d95e20094586803c808b045c57687ef0e0e2b0c4d0810d111203ec257403d807a2bc40128af90bd2004c1d4804b01a500ce541833c804b004c0198025067218844738193152a1e1c56185b480670094578805315da1fbc57b86e113ba058466440258f0e14bc57880130c42031c57c80590502064c030805903260a0457c8af1002618840638025092a09c43c94025804a0114411805903260a0457c8049152a2bc40098621018e11e404d880d0f260844465820911ce2b744c782df0ad614840f486a3047a23244e9803280c32bdc24a82710f2500ce4cd8823152a03141c286a300650166578804915f217cc0128045152a1e1c00980c715da045c3f7805915da0584155405995ee0a7c23c809b17de271c02c8af101360a7c0d3826907fe1ce202cc0090c422be424a898f11ce0e7c4a88406804b1e1c57880130c421164199852f0136275457c84a307362bb414f802505362fbc5b7836315ee0b7c1554049808a2a543c38af100261884063803911c201245578a9706f61d441a48af709461f6c3ec80590502064c138879280b3291c54a8aed022e1d4c38480588093011457880130c42031c57c804b0502064c0308af100260024022804b032623843c38af10026188406384790136263c2068241123a24944908bdb0092138a030caf7092a09c43c94059870e10fa025caf111c22a542a08117086a2bb400980c7025e11e404d8121131e103417f875f069d01262518526808b2bc41a88012807b004c1a88af08067218409d8acc804b18844d388d28027004c3c38ac315e2009457b8a93135e239c1b080db0122087c1b88aa5131626440198af70fde1b841ae859b120e1e9a019cb0d15d9009657880130f0e2b0c1b0802511ce2b0c0098787152a087c1b8899113162bc41b085eb042600cc17b80390136291c38387ef13660d7440087ff046204e435d8b550c721eec01e83b10b7d00f601c8013148e1c1c3c38ac306c2084c2f5809b11ce2a5410f89b310021aec5aa82310f761fbc24e85d50096159c17b803d0072004c52387070f0e2b0c1b082130bd6026c4738a95043e26cc40086bb16aa08c43dd886b01ae29b4541403d96de069c0d2825d16160fbc16d82d3063e0fec27c40338096159c5a88af10136004c3c38ac3092a2a544738361043e009457882130be61e1c56189b310021bec29e823509e62c240f98402804b2c3457640138026064c025857115f21e1c0128063022a0cac1068af6804b00e4025878715f2004c022828100921a340c9857101522a540128e4315e20a7c58680b91572319c6728d4500ae3a0c67b803316a2396404d8c770f7a03e40ff8c5b03be05c40d189e916da032a019c9d511ce1e1c13389b9184500960128af1032615c40228281158602e414f8059013600cc5f7803d1152040c046405991e626843bf404995e2004c14087871586012c38387ef01722c3454a806100962be4009828101722b0c3c38af111ce24d454a85f3053e2c343f787070ae2012404d805910be11a405c8af1053e051c04d8af915862f5c56887cd17c6017c032840d023a05dc0f2849906be05cc5d5406195ee1b8415586c110d20c845eb823d0f4d016602289f3040a01bc530863f0ca205446564049958602e4383804b00260a0415586c110d20c845eb823d00b100ce578809b00f20b64141401395e22bb414f803315f217a4109804b00922bdc2b3806111ce2a54253861b01721fbc3c38ac307fe0d5c0a3801315e601c431f8a6102a2091c12886f309320fec1678b090dee2f8c020886b04ba03ca009c29f0426186c04d8a170132004c10b404995f200cc5788aed053e084c3708a950fde1c1c3c3804915da1e1c175836b053e084c383837d02de06745b08b25165d012604d837d142e05bc3d3819d0d462c941b28aed0172084c3f786e1152a1e1c1ab87a715e6004c35186a50e0e) (q (ReplayFast.packedGroup 6 0x129c775898f01361e1c01888e7152a08e42e18bbb03c208ec146802f0ad200a400e85690f0e170c14681e1177608e454a88e7006214c436086bf017a217c253898f0bd627244118c4500b62bcc0bd803d10be17ac21985b700120c2c4148a4f03a500f605c8a29117a143c050852b00dd007676a801d1d062f3c01e83b1075e16c43cd865709be156419a83ef010e00ec09683fc807b004c01c8cf718ce002c63b82f319ca04946b58c95053a38242a587231c86263c2f58163040e34c44fb807901861da40b8817f164606f40f18b27031e39844478b6d18760b9c160809105423c0c5228d45016100be54a88e70f0e217c4c785eb15ee272441188c900b62bcc15d80b9086600241d48307127a01fa00ec00f0052004c01c800d0022005c2b4885f131e026c2f584330b6e0074004830b194e293c0e98ac501d600f200bcaed0fde1e1c2e140118bd60034009847110be005c0158010802f07543f88af70b8607b40ae401195862be4009800d001e11c4008815b094e217c1cb809b0bd61e1c01888e717762f3c11d89a502c631fc20d841707aa0184034401195da1fbc3c385c2801f003c3898b5115860044029400f9586004c006800f002a14c2007c02f15ee00a457c85e9001e00bc57b8569002e237400680130072217c4d08b510c3202ec23f8577013608ec00483a9149e1e1c54a85c30a821fbc11382c90d060c3c131818102260a6408d83fb02ee0c042bd81ef010d00be00b88dd1806208c4828921061a00bc5718984805f17ac00b88dd1046241449f800f15f2129c01782030126161416e402f894e005c46e8823120a2474490809b127e263c4e48af30e4a0034009885f16a208ec2928619001202ec1d48caf086a24f43c3830706020c3c28c85c307f60302016cd6b107a35140ac401d888a031a00bc47116a1004602e80e315ed003e006801315da1c1c3f787870b850036400800d002200b400e800f158600bc57b806b002600740228011093a23744c780590019003e00b85eb0136120c02887b311b2013429e8231014a06541d883ef0cd6027c04282ed0bd608c40ca83a90762239c40087b30d062e1404180970ad2072400786090b5601ec057807080f7073403d84d7189608fc0be409780262bb43f7806281072bdc6018645005501ee4c78c0310461914482897f04020c544864071931e004c0518863102e25fc07382cf05fa102c214890480d7004c0068aed0fde018a022c06b15860112035c013001a2bb43f7806280b31e1c0188015155e2a545428b730e662b6421f85490aa101160178af7093a00744008011001a004c5c283390c3211f405d8075018e154415287d5019e2a5402c879b05ae0b3c187810d11ba263c3c38015155e2a145b9837f0a9210fa017c01d11ba263c008800d002600e43ff87fd170a15b408781d50bca300c1b78823153e272441c807b0c8a07ec2188af302c219d449f893902da10145208a031452320418786eb0dbe1c0c28987550f32093c3cb81f70f2211240c48ac7065604ac007808706b20b8416d8aff059d0076008801d0022011457b8051005d007600b85eb0136120c028839711b200740354045801a0c32017c49f07d500b6309858b091100460068801002200b44c785eb148e217c561801511ce2a540158135017616dc1d48ca7195100b6006885f08e200ae00a82f4802300344008b950d06098c5a8400d90022be4022809b028a003460f805107dd0036017801115ee263c4008af9008a026c0a284a70f0e00c44738a9504763194038802b005a00345bd8123073e2bb408b87ef12a2101a008c02f002101c6400809b028a17a41f78b11043202d40384011953e208c601898f10022be4022809b028a217c253803111ce199c62285af15e608ec632806d001a0b7c008802d1192146403f802b02460d0c08b822480ff146454f8823131e01fc163855480ff2bb40b0810a80db026c4a74061832e026c069814b0ab2158c1ee402f802600e46a28c7700fe011457c8d3113b214cc2f68cf7017e35ac0b38c95053a382442f8723013639647758801157200c4561809718ce3a0c0ac83c9034605fc01780130062011457c839710be026c25385e90ffe1ff440081d50106032c0ad856900c2065c05b8559028e034a030c15b008a1654018809715f214cc12983971002026c0a2885f094e17a407482cb1622106c20b83f30002235c24384850526079c32483fb08f62c0c0308b6b050e0b0c0368223024d032e5618b8515da045c0b083271462169c21686790b3e1afc16a87370e5e1cd41f08b60810700c457c84a7008a0e5c549801303aa14cc42f809b0bd21ffc3fe8b851002020c0ad80cb016e051c06980d68197004c5c28af9094e01140188a930106056c04b8ac30f0e094c400809b028a217c2f480e905962c441f98001090e1214324806100da0de42a8812708f605bc01f8b6b033a2d8441c86710e120f1c09a8c2f111629cc4428b6918ba0544065402f95ee3b542a58595164e00bc4478df514be0c1412d8b6d18760b9c160809105423c0c52281c10372306c4c788e7145e20f432f80bd143a092a06bc3790aa20fec016831a81a716242bd858307ba0c5c20d83de81972cdc0e2406d882e106c0ad839710be17a42c4857b09320994545828702122304161824304f603f401f810500d9) (ReplayFast.packedGroup 6 0x25cc577400988f200242b4803d149e2be424a897708fe003c5618aeb0176000404e844f08b6008c00a82770236015401a80430322044c40085350d062eb43a785e102de0ca427e830b06a625b42988aee802b005457580bb0012003c227885f132a114c22d8ab50ad200f45278af9092a25dc23f8001013a0084012880100620bec08c81130d062b14136830b05921512018c015001215a4527800f15d602ec55a844f132a116c57c847f08a6239c010885f092a00040158ac3001a239c00089330cf62bba015c09d0a8a2024185830103a60b3c414830f029e090410e824c804b217c4738af9092a15a4007800d15d602ec000809d15f61f8c35986830062178401280951952053c2d7802a80632be41328176804b2b0c4d084e3125e19ec5774023835a06ac1c0402196c619ba00ac00904aa2be2007caef001a2b0c22388e7173a00240078af70ad2128c3b88552801f00345778ac311ce2e742518aeb131e2a540138447087202ec0048823020e07d441c83930ee2306445b8553051a08f4290400d95d6001c577400195e2014423c8aeb017601145618aef004e1e1c006803b00022b0c35f88fd0336235458c4001800229ec47d821a801b01140138aef0f0e2bac04d805108f202ec56188e70ea229ec53f8af9094617dc23f8021061e008c0b2885f001a071c137860f020e26e441c8791051a0054575845715f202ec0cd850d1752003c06a80f10d420b8c21a80250651005600a8801072a0de4281857b0a7500365758aef00a201145618787004e239c3a88a7b094629fc2fb8021006e217c6b5803d01a234c46a289d9186e30541878ab91c86201c01888010ff2232457b804d0a5201242c486a506160b240e98e590ee60032018caeb15de01440228ac30f0e009c473875114f6128c53f85f7004200dc4c7885f15f20594011830f08fe026c05d800906f2140c13180c9046e051c2c4857b023a04843418329049214ec18586690632183c5e08353019a268c4b6843517761af45ea400189461e1c5618aeb017611e401d87f9023600fc004843f11922be457b8569008616a4341805312da2594018856909462bac05d8ac30012000447d828f05220d4c1d1877502f601f43cd40319072261413085c306be00c45ae405397a21e4201dc80100bd008601e8045004e2bbc0688d3115861e1c02888e714fe35144ec85f70ea22be453d8d6b15d6026c23c80bb1572316c0108e43100e00ec08c882f182a014c17d8009007a2bac492892b15fa0f6c6228af3102e2bdc09889850ad200a421e85030302293c400868310be089a029ce59001a20044e3403b95de026c022803d004e0144561878711ce1d4457c8a7f0bee00844038e4318b6319c0688d311a8a276453d84a31dd635ac67b8377160e32545758ab9059e0c0401d88010ff208e44648ce515ee3b54225854b048a141c20c829702e213fc194808b0b1208a463b8d57015a078c0c783cb111e06d4048819f05ce30ec1f88e61108e39640ed8541141e0b2201dc051008a2b0c577878711ce1d4457c82cf0602026c53f85f70042201c53d84a308f22bac05d8009007625b44bc86c104c6140c464868315ee141c0bb8329135205ac49888f706c62fd4091403b95de0114561878700a229fc2fb8aeb0136014c0228aef0f0e2b0c0138791051a01443a88af9060229fc2fb8a7b09462bac04d8479017610e401d8ac3050900ee32581a915fa04f44f98329007605ac6514053850a0252006cd6b19ee0ddc63380d1160e32540d7845d14ea3bac57c878715861fe411c88c919ca2bdc76a854b005205c44f48c77079602b40f1800c804311e4010822080a32a54577404d95ee15a43a88af904de124c41288b6808b2bac0038aee80130024578403d802e2bba018c43d0aa100be3918e091bea396461482b1037a17b406e402b89ce135c26a8aa3041d009e577801315d5007615b82af0a25005e01c8aea802b298c4db8b7c801f02ec22b80f4801b398444783f10131001e578800d0e0e2bb438b800703e2001c007800d0e0e2bb410187130e2a2bdc4c7831d002a300c4e4898515e6005c41b878c802f120c57c853902d601b200ac4650bd6094c1cb866b0d7200c43154007801a1c5c3838aed10be001c00a80310056002415240159586001c00687150e261c5c3838aed15f2137c00b800f063a08ec4c78569093a026c0188a95054a156400a8009010e136c2bd8149025a2bcc036867d023a047c1fd888d0526195c1858ae2802f003c00687130e2a0c7411d898f0e0e2bb42b4849d0e2e026c2f5839708e2057466183bd07f22b0c1e883d702920dc40438001017a270403288d903fa05dc01d8be9027d001e00687130e2a003c57b831d10462a7c11d80071212261460181b3072e107c1fc4007801a2bdc00b8c03130a0004007809b0bd61c4c38a831d04762be441189050c96263c54f8257094e075442f870715da1c5c0188ae31192005418582730866102c64889770ab2100406c80870af6269445082e90a1e1cec1788a29068e001c1a2828b0152009a00bc00f001a1c4c38a831d04762a7c411809b0bd60e5c5ab83f90616107c0d98ae3130900562c1814a80232bb400b833c801b2b0c008800d0026005429840178ac2253413f40119586004c00685310d821afc05e8ab9001e3964008801715f2))) (q (ReplayFast.packedGroup 6 0x2408b800b00221a9421a80130f0e2bb43f7870715d608ec56180150b86007c1488af1100202f404d81bb0222046c002401180122bb40058787152a08b400b80110daa002c54a8019102e22da00cc01900122bb41668681015d004657e8aed0fde1c1c08b84af0f6200444cb878a803300245768707037e06c40e18ac3004d005e56087ff0041004e54a878715da1fbc3838af713e2058441188e714621b8446486a30b721ec400e8259026d002600380430e46382400c801310ee00040058a9515d62ae4721800f1ad61c8c00b8cf71c12008c5a8802b1daa39646338c77184a03446a281670266325420c817f02e206f4593800916da075c4f4818f1882078c0618d310059006600d804315d62ae40058e43001e35ac391801719ee38240158eeb004a00040118af71daa319c63b8031184a03442a588771a8a059c0998c9508320062012c00116a1006e0158af8803305c401c400b8016005c63380d1069a217c0078ac30f0e00cc6b5872319ee2bac7048af11a8a059c25d8c9510ee0094015801515f2128c2f98c77184a2ae4000804304de04cc0448041145e106472c8487017a05fc01f809b16ae006401a830119ca006c1674025800e00cc000802395861e1c01188e703ea3222005cac3007a1e1c578809b00160f0c01d400b95d6115c7418463001e2b0c01e87231c1235ac00b8cf718ce002c6fa851f10ee03440b38c95005e39646148033184a31dc55c8d450266106452f8305004a2db42f78009005500ee473823b0779006e01d801a807b2bac22b803c807f3b541898045037a00fa022c3130049010e0008e82806b003c6b58d31006900fe5938b6d001100de2b68289107100ce57680331586007a019c00715d600cc56180030111002676a8af715f23bac2a58008806717b472c8aed002e003c3c38cf719c60cfc3bd840f065e0eec22582a31ad6325414e87ef15d6382456180030d821afc13a81831d0605fc191831313d22db42f7803f094a2bdc76a854b006e30ec7758032806f076401b404191ce2f3a01fcaf9006500f64cd8516807338246fa802f00e62c9c01c4009911e002201cc88f0071002619b800880730d04004403785ce002201ac017015a2baa016c00f002e00b2019c00f00c500c600781a115d500ae3c380070a5d003600387870b01002600680090369009e00780a2804b0c9412d4023800e05d2010c00f0471007e0078b728037003c4594015800e2752009c05715d500360068090801f004c575400d833e00265778007800e2baa001c0030f0e2bba001c97b15de001c00d800112f625e44ba800315de001c01c8d31001e009c35f8cf703060024576823919c615f419f84d306762c1c3bd82ef058a37d40db8d6b0a3e0f9400a880115e2037c0538af712da02f400f897515de25ec003800115da009c06f86bf014e2bdc6988039001e338c2be833f09a60cec583877b05de33dc0c182c5000637d40db8d6b0a3e0f944bc80090472005422b880115e21c1c4b680bd015611e404d82630b7a24c400685030d0626a40bb401f816611e404d82630b7a0e4c47b85030d060014455401b95f20d8200acdf501da07ac0138aef15da2bc406f80a71daa2bdc721897305520afc57c818f0a960f2c6fa8eeb0052223c1538014800b04642c48a4702ed000e12f800315f225ec57783608007006c004825f15e217dc4ba897912f625944b680bd00022bb4577802701be1afc05381170fde08e457b8567003e00140108af313ca1424001800115da25ec11c8801017a0bec2de82ce8007008c400808118020b3c001807510621d2c2614023952a054c4774021801217dc12f8af100362bbc013897512f6000457680df0d7e029c57b801f0ace1fbc0118b8100420bec260866f1546012c2734021804600242fb825f15e2006c577802712ea25ec0008aed01be1afc0538af7003e159c08b897912da00945ba890b0041009601380231702000412f801b15de25d44bd8aed01be1afc053800504721c1c3f7811700122bc422c83330bee02f41fd82ad059e03dc046800d008e0b242218186800b2bdc2b38aed0e0e2bbc3f780050de6054454a87490065008e4ba8aef12f6097c0008aed004e037c35f80a715ee159c11c88010e0e1fbc08b801b00122bc42fb897912ca25b454a897312a2008401180050de62a0c0aa402388b202f41fd80f700820b3c047850280432b5c294830b0a35007e000811708b225d44bc897b12ca25b405e882505ca0b841ad8bf715e61a944b980f707f610d41b4401b84be25d44bd84a314f62bbc54a4015802a0262004c97b0012310c5774015908e0f9a007caed0ef633dc6718c7718ce2ae41b6400d86aa03143594009800e2bba000caeb0176239c000809d15860034007800915ee2a444118af115de004c3c3858112e6041c1e181f5131e2be441c8c19051a005449189290366249a00ac1e915e608ac05389850ce2328458c837f047a20a4413400991ce002400a85d515dd00565778af9001e2bc400a80090886151418085f300020274404860f0c2a10f43108ac315d602ec4738787152a263c42f802300422be42f98c1f092a15a404e801b003e142402485890af63264015402187f60254098880115e6019c1eb87f9059e000c5ae83d8802b2bbc0068787000224cc2c0400995e2003456188e70012) (q (ReplayFast.packedGroup 2 0x4320400d8f0e2bba005caef000600ac0148af0800b00140274009800a117a003c143000b001c577400391ce002c0048aed045a2a543f7870715d60044352800503a21b5419e87610eba2a0c40e8ac310be00344c7800f000602e2007c00f095900160048aed000a1a04057400580221a8c56682cd001e) (ReplayFast.packedGroup 1 0x577800b15ee2b0c001800715e2000436086bf006e00140598af880032b0c00f8aed000201da003c00b15ee003400489b91586001c41c80131806))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000820a000084080005000000000000800008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000820a000084080005000000000000800008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000820a000084080005000000000000800008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 107, 156, 158, 175, 182, 187, 205, 207, 213, 219, 234, 243] 0x804000820a000084080005000000000000800008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
