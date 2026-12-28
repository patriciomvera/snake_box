import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x1b62ec4d88b)) (.fork (leaf 0xb613c2580b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a616c2b853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619431823) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1021fc3d877) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x114a27)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1d61b43582b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f22e45b839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb215c29847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x11018f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14227448821)) (.fork (leaf 0xe214426811) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1a433827) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba2744a81d)) (.fork (leaf 0xba1342580d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434859) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2b45582d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61d439853) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf616c1d81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14227c4e821)) (.fork (leaf 0xe21442784d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1b43282d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f879) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 78 [74, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be27c4b88f)) (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c470881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16a2b4548a5)) (.fork (leaf 0xb615429843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15226444809) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 79 [75, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba2844e88d)) (.fork (leaf 0xba1442684b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433829) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43b839) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d62b45588b)) (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14227c4e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43284d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x73066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762d459833)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 78 [80, 70, 110] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 80 [79, 78, 76] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe14427847) (leaf 0x11a804))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1101d9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xee17c2c857) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x105603262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xae15429843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc2b837) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c31827) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xda1442680d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1101f7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da2c45682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61ec3b873) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x19e27c4780f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14227c48821)) (.fork (leaf 0xe214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe16c2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be2fc4f81f)) (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x1021f43a86d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1b1)) (.fork (leaf 0xee17c2b853) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a25449815) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x34c3985b0ae15029c43026)) (.fork (leaf 0xe615429813) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x13623445883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17a2744d81d)) (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x106a0b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c29813) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c436869) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xee15c1b817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14227c4d897)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c22844e821)) (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc59897)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee1bc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 79 [80, 77, 75] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba2f44e81d)) (.fork (leaf 0xba14426845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61d439863) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c22844f899)) (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b817) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 78 [94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1021f43d875) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xb615429813) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17627c4d88b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2544681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822844f89d)) (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432855) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 78 [74, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e26c4b88f)) (.fork (leaf 0xa213c2380f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c23817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xae15429813) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19631461883)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15224444809) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61b435863) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1722dc54839)) (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da2f45682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c22844f821)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x1021f43685d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c29817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10d1ef)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d436865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x19623445883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1422744d895)) (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x19623c45883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5b036)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1d61bc35863) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d454839)) (.fork (leaf 0xc21742d855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba2744681d)) (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021e42c839) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822844f899)) (.fork (leaf 0xa213c26811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1141dd)) (.fork (leaf 0xda1942682d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f861) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 78 [70, 110, 14] (by decide))⟩,⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e27c4b81f)) (.fork (leaf 0x19e1442780f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe616c2a853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846c8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19226444809) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1422744681d)) (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43a869) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14227c4e891)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43282d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 80 [79, 78, 72] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2844f81f)) (.fork (leaf 0xde14427847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xbe1642b817) (leaf 0x123896))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe615c2a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c69853)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61dc39863) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0x15a29416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822844f821)) (.fork (leaf 0x1a214426849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0xee1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xbe13c2380f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43582d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x1021f43a83d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae15c29847) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1111a7)) (.fork (leaf 0xb615c29843) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c619c32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x15623445883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 18 1 2 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba2844e895)) (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433849) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da39471865)) (.fork (leaf 0x1021c434851) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10613f) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4768d1)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2844f88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1b434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xb615c2a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c31847) (leaf 0x110619268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 79 [80, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da2c45688d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1b432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14227c4c821)) (.fork (leaf 0xc214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22844c889) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be27c4781f)) (.fork (leaf 0xde13c25847) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742a84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2a4538a3)) (.fork (leaf 0xe615429843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf21642a849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc33857) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2744a81d)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61d439863) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c22844f89d)) (.fork (leaf 0xc21442784d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x2022043f87d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf21d432835) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 78 [74, 94, 14] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e27c4b88f)) (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47c881)) (.fork (leaf 0xf61cc3583b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1a432845) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x19224444809) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xea19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x10d18f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1422744c821)) (.fork (leaf 0x1a21842884d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1121ef)) (.fork (leaf 0xfa1d439865) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1622a452889)) (.fork (leaf 0xb615c29813) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1131c5)) (.fork (leaf 0xd619431843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623c45883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9e5878b56874b235c46a8172874709dc19a423d847a2d021d0c7e114c628e21cfc95506bd0e765838b0d16ad0e6e5a582650d8e1aca1cbc9e911ae1f9c3d743958bea2f242fb439393be297451f439193ce05ca1c7cb45071a2f1c221438d888e2d121c5c8d316950e260c48714870f0dd419f43858d5e2d2a1c1c3ef07d205b21c0c5cd0baa0234300817486ff2d040d8866903ed0ca61fc832886ef06c42f743739696232c1b6caf715b90dae1a5826b06750da60be886b1106219a1afc25f067d0d7619f8bb706710d5627084dd02e90d4611b8b40869b252c4a88b56868b028c1a58124868715d435b432f948e290c5ab432d890e12240b6432987e605b2193cb430de202dc16b431f82a2054c0ba431d9772238a18dc6f50d550c56355830d890a120c0b6425584aa14c2112c9c904490c26226845302e90c1e7fa900483f307e4721430583f2390217dc1f91c7d0be60fc8e3c827704ec6ab42f582763552179c13b1aa50bc609d8d5085df04ec6a741b5836a3522175c1b51a8d0b960da8d4485ab06d46a142d3836a35020dcc1b91a550b360dc8d28859706e469342c98372349215bc1b91a450ac60058d1a855f077466142ad83ba3302155c1dd197d0aa60ee8cbc853f06ec65041c18382324214ec1c1191d070e0e18c8283e3070c64041b798e607c40db8c64853707c4630429996721e7214bcb390f35097659a878e84b72cd43c642558f861efc10a424d946e303451d424b95ee1efc471423f817a08c62b08142845f277c112ca5d1469087e3fc8936842b011c090420388fe05b2100cb450cce07fe1e7843e83fb05ec3db89d50f5d07e671b80011c7107de1198b40838b050c0138148837f2a045418172837b080c4554031883a00c421241b99a3e05f469041b59a7a34fc0d9cb4103662d220d7cd2d173634ba0d1cd591ab606860f38b408277352c0c08d4c8273342c6848b9319bd04c60988cf48017002c6828cf50276002c0e381dd1a0a04e46598cc319aa002c0ee81bb1a0a04e46838ceb19da337c6688cc103ee32c209dccc7171e332209cccf519522e0c655400b83f204e40ee8cc5038e32dc0e28ca70382325c09d81a3035e06d40dc81a10016400c8008c268017002c61a41a18342310a0dcc1bd189906d60dc8c5a835f06d463541a3834631ea09dc1bf191104e60ee81c7037607040e18cd919b6331c6648cc3196632d46548ca31922320c09c81b7035e318c6328c5f18a604ec628413998e631b409c41f983ba071c0dd8cef19e2337c0fa8cd5198632d40fbcca119322dec64d41f599be331c5c58cc883e307c4627817918a107c60d78c5283bb32e40bf8cba838f06ec0e28ca48377071c0ee81bb036e06bc63a8c7718de318c6328c5f18a604dc62841dd838632120e3c1c1192507160e281c3037e321a0e2c1c11929070e63e800318fd0706645817b191906fe0d181bb18f1068e0da81a318d106d60dc81b518b106e60de81b9189506f60de81bf20023ffc61241bf801630ca0dec1a1188106ee0d181b718cd068e0da81a318ad06d60dc81b5189106e60dc81bb1ffe3ff461141bb801630c20dcc1a1187d06de0d181af18a9068e0da81a3188d06d60da81b71ffa3fec61041b7801630ba0dac1a1187906be0d18c45035e06d47fc8ff7183906d60058c2a835f068461c41a3834606bc7fd8ff9183d06be0058c2c834730ec0d0cb37186d002e5998c28801300245f6800a831700245f5800a831300245f4800a830b00245f3800a830700245ef800a800f00245de800a800b00145b38006830300145b2800682ff00145b18006800700145b08006800300045af800282fb00045ae800282f700045ad800282f300045ac800282ef2ce459a8b5282eb2cdc5998b5082e72cd459c8b4e82db2ccc59b8b4c82cf002c598800882cb2b14005416394da002a0b0c9670015057e3d5800682bb1e9c003415b8f4a001a0a0c7a3000d04fe3c08002827b1dfc001413b8ef2000a09bc777000504d6003876d000904ce003876b000904be00187670001046e00187650001045e001876300010456001875f0001044e00487550015043e00487530015043600487510015042e004874f001504263a48008820f1d1c00441058e82002207bc73700110366384800881af1c1c00440d58ad60022069c3e5000903461f18004819f0f8400240cd87be0012065c3dd000903261ed8004818f0f6400240c587ae0012061c3d5000903061e98004815b0e9400040ab87360002054c3930011029e1c680088143071c002409f838a001204ac1c3000902360e08004811706fc0024089837a0012043c1bb000902160dc8004810706dc0024081836a001203fc183000101f606c800480f7035c002407781aa001203ac0d3000901ce068800480e3033c002406f819a0012036c0cb000901ae064800480d3031c0024067810a0002032c0810001018e03f800080af01ec000404f80ee0012025c075000900f60398004806301c4002402f80de0012016c06d000900ae0358004805301a4002402780ce0012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6440c340b782f6037405b808e88d705ec25743d7969611ac36283d7176e1ad2305c1790965181e0bd80bb011d12660bd849888ef2d0c0d28476875300041d88577075117ee0be81df035a061a1ecc17b07b117e65a48b1116260ddc5a1439782f60e5a1afc34b06bd17de2698bc909a9026e079817b017211b4134809a8beb1ffc46281fc8be7135c5c084d08bdf28dc6008a3e84170cdc5d3833a84132cfc1048b97041517b65a586b317ba1aba206c40d0295036e0bf80da8bd71acc5a545e98d562d2a2f3c5ef169117964848b428bc724145a145e192062d0a2efc00712d517764558b3e8bb700044b745d983122c822ebc9b51689062e0c5873e8b9300041d445c782fa061a2e2c17b011d170e0bc8032847308e45a043e7800a0f9a2e0c5f1169116fe2fc8b488b7b17dc5a445bb8bea2d220e4c181039108d611a8b40841f083c59f45b984122cfa03cc00300f108161028b3e8b67082c59f420d841a2cfa2d8c17d10cd0b6e16d8b4285bb0b745a142d985b22d0a1ccc00707310b7e16f8b42888311045a245a9914e2cfa2d2c8a1167d168e4548b3e8b43228c59f459f83162ca2224c449168910fe21f8b448b372b845a5400980122cb22cccadb1695165e5718b4a8b2b2b7c5a5459395ba2d2a2c0c6ad16950b2e0bd87ae855700243a641c38c0e18345aa40e5859603946898d0b1a120562072c581055603940e18ce519960aa411b84c5053a07c427a829b18ba2db462f45818556337c67181c301cb331c0728cc88af7097c1b88340840f081c59f440394921fb412643fd87fa100c0b6457196921bf45a481b1035d15be07c80f502d915b61be8059028515ae2c0816c8ac70024394874c8abb012c0ba44f589ea31c2218c4311f9115662188fc685570aac67f44c5898a327211bc2371959010e021804f083d152e5a180bd06fa0b5a2a4caad15660d422a3c2c1173a0b122a1c66f0cbe2d522a0cea908aa3aaa29ecde1122a378a29ccef914363bea29bcde11232378a29ac41d0192107a297ce1d06f6386a295cdef1be237846f18dd517763732294c121170e047a293c3cf0bf114960d885f68a4710945b584208a3f14c407782148a332d0c37e80b505ad14465a182df05ae17dc03684928a1f2ac425a450981f61cc41a0423b84762d02283c1ad168114165a5835116ae2bac56f44fb865e28ea27cca1714262d5a27bc3b70c021742252c7bf0f8611160948b6b02490f7e5a180bd05631bf416b42ad95be273214fc883111205ca0facb230f210776140827f02d9071e1ef8b4a837711145a241b9911622340b941b58be62d220d7c673094904ee0bc8784826327544e88172825b051c5c0814c820728e46088a34801706bc27b813b036a070469d81b9055a0a7c00581bb038e077468d8d091a3a331c0fa812d198e342464c8102825b328465a8131198e3424654812c8263330c6588cc119ae33ac0988d00853f0a7c66882b10272339a156c2b102720ab46758d030016347227bc1a31ac906be6bc8d7709ee359c0d78d6889ef070469b82eb05ea0b360d18d6283830b3427b82ab1a0607041568cec89ef34641558cfd19ea345c6858b951a110aae0e08ce919ce07d40e1c1b7199907060db829f19a506de15584f709f207040e184f5036d13e62628c9e89ef08dc65744f598da018463744e39c52001c71544e19cc6001473244df9ce2266c73944db9e6a159c79944cb9f3219547cd443188623f143648fc2886310c45a544c79fca062c7f342af9fda00247f742ad853e335c1578237038e32ca14fc2ad098e131414f44c7846e32c2262cc99014a326a260ce5716920f4472a42d785ae2d0a25fc39102e6262c51a44bd96960e941c88ada846f32a405f8caa8137026c047423396962b8457189e70749020e5a08233010608da25bc00107e212da25ccab3154112de1d883a8896b2a946078aa089671f743c38784895f276c3da87ae88cb119422d817488eb2d0c23a80b502e912ae5a58adb18262b82101c47b04050b861708b42894f1ac45a5438f968a0c240ba8053071d031626680c509a512961e785ee894729e453d8172893f229459f426184c2098c0b6449b863e05d4020812a8933098c0474497931a264c0b9406180c22d0224ac5770b9e124e300860302e9124607380eb02d9123e5a2844508922dca23cc309083d11de17382de88eb0b5c16e808508e70ba40ba4471944228940bb446f86120e32230cb490af62a7a15fc2bf16ee0b0a22ec603032e174a22cc375039a0d72223cb49078e1804221c5f9174217ca1ebc46b07ad10f652b8a6116ad10e64f487ff146910de45888b516ad0f8e5a08b4507c619b41ea843f0466030c0418174872327a41c844338fce27a451b44319f863f1457c442b88862d12213cd951b5510666f082ed1bc50e9e5318a4086a32c241d3423d968208f45d08350882f19cc222441586ea05320c2cfad030a3eba209cbb5066d10461b8814c87470dbc1d1440f9df2138c77d439f928a0dbc1cf440d96fe051a205cecd1dc110267a081831e850f867e783e087ff0dd40a343e592162d0a1f1cb450cda110a1dac3b51fb10f861da8fd687bf1ad45d986aa87bb0ce45d8833487b7221c55243d98fb61eba1ebc6c50d5d0f565a0866d06a10f4e7bf86051f010ed67e981891fa90ebe46d88d902e5)) (q (ReplayFast.packedGroup 6 0x3d3c35a8f508e0f34b40ce8d2e860f2d243838b4083e307c402383068f373f8c1574799838203923cac7f30f9a0b2a39dc0e106ea1cea3c8c06b00d204923c7c6670c691e3633385e6835f06bc5a446778cee19a4551470381c21c0a20bcb45079e105a3c5c6770cd22a9a3c4cd0b02b234223c2c7f30fee05ca3c1ca7715c900de01b85c28f032d2c5888594809b0ef43df89fe806b00d402685c28eff19a431a43d98f9a0f623bec1e507bb0dd41ee477b968201745a086730362078c0fb4779879617223bbc03b0b851dd62498394812302bc04847738bce16f41e3809f02e91dc637886b68e1b0dbc386476f92e2176a3b6cd8f04ae36423b5cb49034e180c1ca42379bc224746f141b79afa131209cc1b7027208da3b4c4930e291d9e1fb83f10e7d1d967438e9c8ec7363c4578d908ec32cfc0e6875a8497253c125402d824a00b4090475f9b1e09246c8475d9df213cc77d475b967e05d4342803f0d911d6638086f10b291d5e5a481b5178e16f23aac0bd02851d4e48f81768ea3025c2a3474f8dfe1bbc2ca474d9b6e36fa3a5c6c70d6d1d261ba83388e8f378448f8de288e33be42388efa8e8b066c2e94743879a179a3a0c67716810fee20083fb02d909ce139827502d91cfe133826902d91cf605880da8e770d3c0e683388e73014411a47018e022d2239bce45077a391a382c5ff0e091cd61a9834716a91c9e18f81228e23243438847158e2a2d2238bc7c30f7e048238ac3cd08851c4e1ba81428e23244c5ab470f9de23c1a048c0910b891c360f283348d2b017434a415f8b42057c2d1470b955a2acc5ab4709853e2a82383cfa30cee3e92382c5fd16a91c0e1a784588df724440bb46e98dd22d22379cdbf1ba91bae3db82ca8dd317f433085bc8dc71ecc1654367868e0d9c1ae46df96861bf40d8854a8db703ec1b881428daf03a4076816c8da72adc5558aa68da30b6c5cf82dc8d9b1bbc37f859880132ae400446cb84ee15fa364cb3f0b722e6410746c58aae038c29046c386de0d02360c885110205ca35dc5790aee05b235aca85169616462c88b488d6729dc0e386ef16911ac60c786af835a171a356c47f01d21262355c41f1782108a34dc93d0d03221c49b457f81de1a02017c02f007a049a170cb4305be2e14170456b8afe15aa34ac03701da073c2e1468f926e09dc4ae8b428d1b09f413d816c8d170d6c04b81208d13163c2c6816c8d0f2cfc329819b040b08145d282068d0b090412281748d0703ec2ab85208d030dbc1a781cd0681110e2218b48893302ec04b84988a1f221c287467f96962bcc53b85928cfb00e40f485c28cf71fc41654679880a101c0b6467594fa29fc0b9466f930a176a335c9991469198e7838f09081e3bb47678ed88cbf2d242ff86e50b7d197676a8ee88cb73abc76246599d063a6216ace831d3d0a7614e82d48caf379c6fd46519bce3802325c2ef1ba1137e6dd8dd089b736ec6eb42d385a636aa04cc0991b0d132e6b68d86898f02646c044c59ada3602260c43109be37f2218c40909b637a2204c2ef0996374a177c2ef098e36f2177c2d3098a36b2169c1a305de365a0d1c09905a6360a04cc2b7034635ba019c00f001a05e402d83830065023e0bd80e7013209d404742eb964a1e820dbc1b705d508de0db8cf9046e130468842b7836e0adc2048cfa830b061421844e189c210c2322cf7d1f11190e7bd8f888c773d747b542fb9e3e0bea31ccef51e1918de77b8f0a8c5f3bd4785462d9d9a3b8a314cea51d75189e7538eba8c473a9c75e461985e63a3a0fcce0703f1185e70481f88c2b377c6f946139bba37ca2accddf1be914be6d98dc68017002c6d142f580163682175ccf9056d06de17581b7199d0bae6658ce4855f3f7415742cd9fba3f82072c0e51b150a6e0728d88801703940058d8c83830a6c6b840e58a5e0b3417a82eb01ca070469c452f853635d227ac29b1ae50abe7ef82ae876b3f441da44319f7e10c2271cfbb0ab106167cb818489c33e540c243059f220c1217dcf3105f50be679782f885e7394c17942f19ca20bc2172ce4f05c90b5672582d483f338640fc42c99c2e0b22154ce1505510a76708829c89bf379426dcdcf099736e4263cda9098b364c177cd7f05a7068c6b542b79a1e08da0d1c4c103460bbc1698d311a1a0ada0d1c1a31ab9130667b8409999633820f8cc5f03e10c1e62e81f0855f0c1c15784c71fd50abe1578ff2860f0c1c20484c71fd110261578ff0830b06147d584cb1f4106160c28fb4860b0c147d484cb1f3d0c160c28fb285f70bec26d8f3e85f710247a642f985f2136c79e42f988123d2a179c2f305f2130473042f989c239ba179c4df1cf90bc617882f30982397a179c4e11cd90bc626f8e7a85cb0b9417884c11cb90bc62708e6a85cb137c73c42d585aa0b942608e5a85cb138473442d589be39da0fcc1f905aa14bc71342d589c638d2164c305059214bc71242c989c638ca154c2fb055214bc71142a989c638c214ec2f9053a14bc710429d89c638ba14dc29b05e6039469a82e48537068c6b04237846e0bc416a82c91a6508de0d18d5e83e30aa411b84c5053a07c414d84f48c233c947918a4a89670a7c24b81730f2e12ca156c6c70dba0ab218acb4b0dde0c52306c17b0f621eba293c17b012e023a257cb490dde149a0c3c17d0af2) (q (ReplayFast.packedGroup 6 0x159c53184cd07922d123d3cb4b0b26302c2cb473783ca1e9a288c7f10fea06fa179c1930bf50b962888b4885530aa4172429b85363672072c0e51b3d0bc6178873705e63a4248fc2f11d190be61788e8a82033c7417c40ff81fe04020dec04703791f5657987d481e32194078833906e91dce3b98b4891932324443893d0d1d1de600a877891b304bc46c48a78b4e16ac45348198e660d2c07781e50d851ace35a86b2824f2734093417188fa05c2380cb1116861c0440c47bd8f7a2d2a3d4c35b0f5120260f08808923718fc3298655167e221c25a46cb8e621b2a33dc8c50f6e19ea358c1cb0d6119f61fc867c8a4b2d243788524806f016401b4919938211944e3818084eb09d407f847f0c0d12de2bb847b079a12da2f8cb49018603442f847a58f4a3642265c43109950d160a88344922f29243f08a3a829302c40a44891917e224248ac999132e05ca489c64f0c922d52488caf70b29242e2c4858b02d924264638592920f3c6c17c437396962a0c1b9490580ba170a481cb4b133206fc2cc47798d121de247fc8ff1695240653b8af30b2d23fe4e68af711821e0247cc9cd11f10406080816c825703bc09548fd81de049247dc86f0b6123e60df812691ef173c2ea819d0caa16823b8c2770ee1218613582c0824f2bdc09342c186960b02093c8c110c1047e0938b89023d23ce2c1858502d922463db889091e3156c290463b81fe1712231c14916e2052a17dc2fb0c7500de06f81cf006d117e22f846316a901a6034806d058123be04e844491db363c21b8d9084b3363c12c8d9087ff017c1ff46d18da22d0a03ac07500fa0b02038c07100ee0b02472c887128a239449b48e792ba24da472c8d1119e05ca39ec021003e0064239873c91c3275c51b8a4891bf263c5318a348b3f2c042cf48dd931e228a231cea908c63aaa46dce9513623a4a46cc4a3117325d42ed445f9d56117c75448b79d522f4c75548b18ac2017c0a548af932e06e22f5cb4b0b022f6c2f5486d9682079443648ab94c622a65248a40841f2cfc1078b6f0419225e5a4860303521d5a0ecc89702e6265c51a41d583aa07640b6417193ae100a0b5c70502d605c424940cf819e05d2453c49300e70af403982c2914b2d0c6e5853d1baa37aa308ccdf0c2100fe01f82450421228e51f8bfd146922860df89970bb51cf618f873c88e70b9c23940c78bce031c2de489981de1f6a44bc9dd13c205ca448c9e10fa20b2a29bcde11bc614dc4908b568a5705540ab81c3063d0cf66f8852b1b96375219ac33d17120cd243fcb4503762f1421547878f0e04ea11bc2370e8e05da43ec9d310f7292451b48119bc220446f14879967e0d3c2dc44798c7e11e243bc0b90b8921ce06e80df02d921c629d8b54808714d40218174905720ac7b3486d8cda07da434cb490cd2179a433cb490cd216f2432c8010ffe05ca431c143170e0512430cb1115c913462698bc509a10f8e5a083e3168a2d0402a866d0856013c1ea440d80a61032426c84d1681217e00184ed02e92176022820688f30fb423c485b863e04b242cc1ad0bcd215e02087ac90ab064c15e42db96860b7c5bf82da84732d0411c8b710475214e1ad82bc87c7017c1f1485183261732427c04102e92136028884b86fa07da0a3c14700d6050a424c15101660522422c12100e2048a421c561017a1332420c207011216e241fc2bd01160b0241ec15502ae2d5241dc0d302e920e659f887515621682418c98f09f920b630083b70b951c1e03b80710575184615b878889fb298c3fc8a3489eb292c2b384fd147d06060c08176809b2bdc02641c18e0e35f45a08b3f1ad21d7c0e08d851b310bee30882fa88631c1c27a429d8e6e0a72172c73705c907c638381f108623802178c73705e1186639b861885371c1c14d479d8e0e070204cc1f10e0e0262072c70701c9192e38381f10c95102638381f10811131e0f88707098d130638381f1098114be0f88707086237ea169c70703e20b4a0d1c70703e2068a15bc70703e20ada09cc70703e204e2177c70703e20bbc6eb44e1801614ba183c30709c106161838184860b0c1c182463b8f3a18ea17cc61105f120ae3ce8f5a90531f943f481be904b0dc41af46218c42195455148218fe627a451a481f82da080c1e684cc903b077c0f1816c903705d424983b70b9d20665a481b105bd07b619e8b91067d07ae0f581ed02d9205e46388c116860dbc13c8b910679204e20c8dee90232494491817687a30f445a4480d824e2da4092480b93b2276c0b948098cd206b40fb480781c60522401cb3f008a0d6c34347fd8a621fee01c812089df37841818de289cf139c2778b548fdf114c02084228fc70fc41fb816c8fbb2d2c4698b110b311f6e1a5820a8fb3342c4288d088faf2d0c37e81b105b11f5633a817312ea2a3a3e9c1e506de0cf23e5cb3f0f0e253c2d047c786e2038419d47c383e21c1c6be82d28f8329243f58a368f7b29dc2cb4451889e11445aa47bb94ba29023dcc309078a11223d7c0a3014a27fa3d6c12316ee049a3d5c09d05d20b123d4c19b008a194c10842799182231c5a182790f4f0dbc19f47a59b1e1d7c4588b3e8f370ed427183e10f351e8e363826b057d1e66077834b0e62082a17ac56714c610fa005c70705ea1e8c6bd87a10f32002a3d1c29b00151e863af8d668f3b) (ReplayFast.packedGroup 6 0x375453f4aeb9bfe0aa241dc4d713f620ea0c2cf771f0a0c140c248cb9696232c1b645c987921722211c42516de108a260c4c1053903d607a80b902850f7607d83dc8b7321941124291851a0a442e6435986b216e2573c0b308c519f602c80df0cf92b8e3cb813a95c30bac3c94033807200ca56fc47d0a6203bc2904add817a218a56dca5d131e28fa2bdc0e1069615ea428c6c710a12b665818aff16ad1f3e3e7867a8a6714cc0c5464b8cb2192a45ec8bd117e05ca568c53108390346291844501a20c7a484cb4b15ee2422564c32f10bd2b1e0c985c6958b245443e4ac395d21652362c47d0a621b12340c8d30d010c6e23e831a8fa323443e846eb817e1baa4a9c47d12a528f65318a3c866f09b44698349066d25a60ee85e88fa31f444b4466f92ea19ba560c75d02ea13b677c84ed1df51eee4e487ba90bf10f452047b59df23bec3ae885f08e10f663da83d885ff378417f8de2957f245455eca5f148105fe0c785c682ef05fc0bb4abb9536164a55ac19b12e5293e4c788aa945722fc1ec44e3938205da1f0c4e307c11ae635c86bf16a9245e4e48a5f122d25ce36e8af30b991f0e37e8b488cb7293c51587c28c9725cc32d41f19456293c0f8462d92e618b2205c9730815026651580988a5f28ac527864a881328ac5278408898f28ac26344c19456293c26044e19456293c29742d39456293c16941a39456068a09cca2b0271109e527842685df293c51582ee876b293c270400b949e002c6d98dc8867b0cf41da43e1867a0f82555c9731d912aa65278db0952f293c6d740af92e63b2a049c0af012618ea487c6dd0d8e164a3ddc98f0f751bee48786fa952329243f68a36807700ec07c47bb94921fb43dd479b8fda24da0c2c33d030a1e6a546c6b515171dfc5a44a8984e615fa543c4191b952a165a581c704de0c3253fcded1b6e137a53ecab1110e2a8242ec6551562217459f4a7b9696274c33f47418e8219a454f4a7594c6263c51c4a73949e28ac26384270f420b4a328c6510551064659f8045032129c65a58af5121129be03b854683232cfc0c882078ca6081a536c1931371034e0698a6b814205d201ec95d11761a6a013c027007a08f2155c55f0555296e5a181b105c129565a589d3122122de74988b71d290cf65a48fcb0dfe3f32181cddb06790bfe18182ff02e9294e13585ea94a3074c5a04a4f9b4a09b46d34813968637346ec88128fb32d2c3ec85e8949b17545ce85d0948b11cc2a34a31807a05d242cc6f510b126464158f769317262c4c88172945f195c14e447982ea010423c408f817611b40474a2d89aa2e1426b470d8e661c32308ca2b19ea1e240d1454b8dea152a15bca2b056e1842515ccc7199203f24dacdc11baa26d2514c1310bdd289e17c8ea08e8b19043a248598afa1cb423e874a8fb32f8c25342b7856e04e43ec8cf4884302940518a0080572d2434483cf10b100960158025084128861db84f7173a17520c0c4ed1442060250ec6fd0e9e0e945a14397817e02f41cb8b42877305d41dc838094370ec41e6841d015a1332232cea908ca3aaa50bc2a91bd637fa48ccea912323aaa509c46902d9283e04a8174941b1e1446f4a0994121662505c7ad0252292c3d7497984be07b2154c97905510a764bc829c859325e4164461792f2185a0fcc97903f11c9e42087269413301c2cb48ab8fc222aa0c0c18102e90efe1df85c8940b292c4c785ef13a515ae2b5863f0c6903e607c80590b85280e5a483cf095e021c2f349ff8e5e1c324fec1b310d22d024fdc4d700de13324fcc6ef0dfe166a1b6cb4b13a60db24f7c05f0e2527ae3ef893f126d23ee53d88fa93cb09c424280b90a4d278e0cc86030ba5277629c8ee48e9b37bc19e853d0e99271e53d850e938b1bbc5a449c380be04b24decb4b11a62c3c2ca49bb8d8e1bbc23e826b0d6d26e636c82bc8fa7292c2988a3713a51c363e98b890e1922ce6c788b31b2126de75489c71d5526d620c8dea928f24ec4a38b56936700140bb407180e223ba4d5cb4306e20b7404282d69353021c2df42c385ce0b0a39ec09d0e791e363c68b48934b2d240d88868930726644c149a396860b9c0d482da933b2d142248b730375232e46588cd02e526565a2867300be10fa4c4c34b1309261e2b48450930b054447748718a8a21c24c0c98116910e4e4c7839293071fdc496461b92e2186c5524225931e08924c0c67312d925fe5a0836f03ca0dfa4bec0bd0aae13324bdcb4b14ee250a4bcce0d06c6382a072c0e51afa36124b9cec11d7e275a4b8c741169107f63f381fc87830f042e4496f967e24f441c496d96921bc41bb496b968a017c2ad843e848f091c1218b5492d31ed4165496780e201d403480da92cb2a9c6028a9e92c71ccc0f2834092b72d240d78673079e2f842e04955804e00f411a441383ba23cc2e3433981de0d3c209833890f704c443d495393ae21ea4a8c73f066d1b0e12f86c28d0325743ef8680929f06e44ae894d8fbe24da4a5c34b09220cda024c0490275249e08b892692930d2c07783369287274c384493181f61df2496c9df14be28d2493c29f0c1524966f082ff1bc5248e4cb899907491c2657987a68bd72d2c36385ea8b232d243778591035d185655887088ab318542ac8de11bc637646e68bbb1b9524864cc8aa08feb0d2c13583408fe3)))) (q (q (ReplayFast.packedGroup 6 0x168a376c7cb02e5027e1f6809f0ae62d222b5c573169114ce5a588c706d9027e2b8809e860311cc3768174813f221c04f40c996962bcc299409f958e19b42b0805f01922d241e7876b07620c7c06e809f0cfa0c042b580b3066622c25d8c1ad04052b1e5638b4b1686234c4ae894d176219b45a48bb30cda2f045d14bb3843e0d8c49e81e501c21dac5e083b70f1e20c41958b9302ea027453788ee97632b1c4e98b4a929b25144a64ba986fa2d0a433cb490362219a5d1c1e50e6618d25d0c24f02e924460668910973f0154215491181821702480cb4b118e2442209c9011695067e04682ba831b06340cf8412971b02242e9489194c6262c081430182ea0c2402a844a83d31ffc448409f83d22e32043c087013e08e217ec30105fa05d20d2c1a505c51ac65a1837d173509be13786b0972b06dc3d08b2094072d243778a029143017c1be8b94885310a445083088bc7069c43345e18bc2178c6048b4292cf027409446ed813a259a155c6ed05552e6e5a186f1171f06c416b41b7899606dc54b4ac78afa2e3a3fac72f01c21fd20f0c1e104de06b4563402b96921bbc01540c9818203242254b999692069c301875697170b9c5c54b97863e11125cac56115b913ee52c84fa971f1cbc1f6866d171d2e4e02a8b9188a621fa5c7cbc103ca18d25c6c1e102d92e2e0cc82be8feb07941ba87f4971337ac16446e18d6a2a7a35ec6bd0dc12b865708298970f0dd407a446193a227540dc8460970b27444ea8b8383720d62308ccdf0c212dfe75b80ae870b2d2c2ba86ef07092df609c82b719ea0e8466f47c58f8a2cfa5bdc72f13a62d2a5bcc3f50d8914ce33a87a6846f08dc00182fe859b1b5429942af859a0aba5bbc93f0f35052e059814a96e7077459b4a3d949228f2599c651166607c21d3c7f9074d0406781810096e309ac59bc0e1166d25e61b7897896df038c478433983b60ce25b6c91f1d410f96782810083af2fe41f2417f83ae05fa5afc00716ad28f63f08a3c950b07741a7834081bb03745af46fb91761bec47143158dde2a1418a48a5914a2baa5b5cbe50b0119be53c866e966f0d3c0e68b3696d304e42624b679d6e2aa22f4c47d0bd12d9609c82b719ea245c66f4b63808a14c40904b6183ba14224dbc8bb13d517a637785e8902323342b689b70cb220445174b5f8172052a5aec05300f12cae6db8dbf09b62caa5adcef31e0d2d660288492962b02f4231429d9b6e10245178a870539002658a8008969b05440aa81531699228605888628fcf297c3fc8a3a8fcb194c20e432796860df419347d18fca1f42340cb110f0500ae009800f0055104e00b8013082518b64a286808c2f045c09788a08af304543f342f38af2099c17942f18c2e0bc20fcc1f905e1186630b8618867b07e430c42cd867a0b32057c0af0c592d4e0578ede955302bc76e429b85362aa2072c0e515510b2670282c8952f366c54b4a7f8dfe2d2247bc5d511ed09ee13d8b428d1f09b434745b38b662d2a4e5c9d3149d19be4e5866e90b3099442c49bb8aea26ea493c115124d236608b88d88ef300443bc494392862d2a3f8ca5f0fe1205e1368816945715cc0e886410efd206612f8818917f275445f49e58f6628aa019c0df0065202606e89e48c37195430d41bd833a06f21cac3951691201e4048b40852f018414b42a9855229fa069c07d01a5138641e8806881b054c206427184e2025c15e40b7812e02da01dc3f70075073e0e781cb02d90a76270829c8077073c01d4b47931e2a7a56fc8bb126d0b7e16b806d05bd26d66f5865085532d1c4da41f183e20aa255fc27706e21422555c6c711e616024bcc34912f1237652e88dc92fb109c26d45b395de165a2b7ca490fc22afa106c20d16d216ca0e0c1c1152d15b675a8aaa8a970c7c231427d8e622b7a13dc6ef08fa25f41e68557017a152c13d827d0ade15b440f4b51969606fc4844b4f8d6a15d44844b4d82ae15d435c8380968f2ccc6f54b2796962c9c3d3404f809e135a3adcb3f069e0734223875a967b0f1c2f94b3b80fa133a3f3c11b0fcd17562ea8b990b9d2ce65218a57147d2cde1ba8340966b1cc42c98af716952cce29e8dcc8caf195c14e47d9969609dc39887d8966302f41be886286b3263c58f424384860d6256fc55307d62b7a14cc0610531195e26f865689c73aa475589b709c51b863708384962f2d046be875f162d2cbe59f834f040d26ee39889ba965b01641014b2b94fe10646f546a38d461a4c15e44f1969615d452944e989d213c45aa4207967e01141034a5394a62d2a0b7c16f02d52ca632a8a4c964f2a041d283d9037d2c9670182c896472d0440140cf808a2b42027c9fb009e033a590cd99152d2c7e5518c19153d1c265a58a770e112c6e1c18b1a89e702cc27984ce963b02d417148bf8f6e22fa58dc30d0ef205b2466ceb3155521e65a58af7119a164a3e2c04510f108fe1be823e8c1b1f143064b198eb60c7c5734b17898a109a589c26f04e205b2268c06d00fa13423f3c7e710f522fe45f8794904b03844124b03889a0f9a580cbaf05b121de2b7887695ff109c6e044df884e137a0c0cef91df61d740c04afd9d123a720c0ca2503012bee7598aab1db12be659f8349039a083a578cb45078611341c64aed85fe001411b4a7f9b8229fa0c2c82b1f72061253fcdcb114a) (q (ReplayFast.packedGroup 6 0xd0e377834286ef2d245a083cd06ed232e59f834904090f8e1f18b448f3303ac01c890485b301dc16c41778ec605dc36446b784d61e62165c0a510160b2a155c8d311cd07760ee86b68227265c4cc88ca821f044c0878543055524ce0d0888716820dbc19f455d908a1574355418b86a6062a140ca7705011f1659f81cd0f891b360d381748ceb0dc456e459b9696276433a428195ea166a13fcab715721c42066cb490ae619a43b58bc8815702ac4e98b9281572d240668a2b0c8215cc33489330ed61fe43ff880106ea2cdc0558b37169215cc13f8281175902ae5a581bf0d9a21042238ab505e609a418f80ab10e51bfe03986fe9793111c2f1831f178f014409640cd8fda1fe41908317169215cc33480fd0ed62f1c5a485730c8224cc2238a7f01992f1e18f812d00a226140ba4ba387ea2e8a5d6c647065222e2580c241032e08423a2cb4b13a619d2066cb7b0e5e2d2c25589870d6a1b7460d8ab5019a1d124dfcb450ac20f3c4ca4775969215cc3ba489796921bc42ba88968f731ee40ba43a3903a0e8a22acb0105ad05ae2eb89bf027611540b546a784da1a9a408c8cd102227047544b6b86961cfc19f498d92e2175a353c6a70b3120962128bab104919be4c6866e894f2d2c5b584a697272d2c2be872f14a52aae59f819704820832516c03502d9253e5a5880b121122e60e8877e8f57097c1a587aa86af278c5e083568ccf25c433389648e8f10643a38b42855b1b1c1568b4a85370a6c6c780e50f3a35a46b38bad1b21096e023825a84bb011c12e459f9696135c5168a7f0b3e2d0a458c8af1171102620481f0885b0fac4584429885a10a22b7c9c90add0b4e469894e85530b4c1544905802224124f3caab16950c5618a8b4a8d03277c34046bd8d7a2d2a0c6c00f031907862c781e0939f2e4c5a245e98bd22d2a4dbc95d136d166e5a5859b182e164a2f2c4850502039c04843c193d20f020ebcb4303ae1792328c37b0ca11a562008694816f098c05b47d1939e1f423e7c9cf0f9d185e4f386169787007400c86c8977f008c00f86c8917322340dc888b026222e25decb4116921ab417987e28dc727a4371437792e22d2437e83769777011c0904bb996921bf42234205840a2cfa5bac59f16952a964b88aa4871b0c241c643af875e2d2a507c23b0052283a1c6cb45071a2dd42244ba5805a0c0219cc733067101be03e806f05b1107e4c9813a82df074459f416b808e107a0b4c16b02de05a42494ba180fa01bc1714029847600a40fb4b958ff2298c0814b5f974a08d21d4c3cd07512cce5a2867300be28a44ca484782b2211a3fec6d70ffa05b2595ca7714f92b9e57988408fb32d2c23e87d895bf159c2ab8a38935326a42f347d58c0a1f521e0c8d70f290d865a4836102e90eae1d583c0957705d41db8380950f01040a9812291d3159c52e84d28da313bc364431d817e0c7447188e90da1178e5a481750926178a0d2c2e7034921ce439816d00b204b211ccb410d0a05d40d3823894df06c41be82e294d301842eb4a599062222c44683909463274c201414b82a2052a2e2c0b90b89210e37a884294532f2c2204a2380f601ac2694a1f922a28a2482c81d120928462188b411afa36145ca49ef9b7e204c6ed874c88d311a41e685f2930f1cbc2ca45f7968a0f3c2a9899501720fea177c553079e27ea0a2c0b30bee01ec0a242a9856e10c46c28b211b820bbc15481f08487090c59f48419696274c2c9483395622a823e4c55b01f627ba274ca1f09d2288c5af440988122cca3e3c15115cd1e4653487c9142108361068b3e8edb025c429471d99ea1e2426346ff8ae6124c3a2403d807a073459f46c99b1e36445a0876d1741194605f88330285167e46985988ad71b244208a30891f09a43ed447984da1f6a217c3c31689109e390872b16a910961a5825f0f8d0a7666f8cf50f120a72100ca470b3d07c615b84311b0a2c842628427165636dc20481f1150e1942064c7f915bd027e1f68bb90192027c35a8532813f2ee45a580c915ee231c04f866d169208040f2863f0c6a1a6c199837b0e662dec1958595062e2aec37f8a91146e040c5cc8a4b0ace148c184879113de00f4158436189260f142df420181fa2d245dc8b4b0192231c52a87f90dfe2e642238561063e0ffa064c0c90ae62d22064c63f17722d2c24780c906ea017c2b589d3013e19b4100824d14961094226842f10c61dac059847884032d2402f820086af066430185ce819303242b98b48819303f4247805f047e18fc3f688010ffe03f42478bb91696274c04f8b43019229345a486010bfe180c18f8523061226141ff835706c2261a100c561040119d65a58af30ce9123e443848f0ae62d22094c0970251123e2b587f917722d2c4e9809f0cda2d242b8876b079e2d0c4ae88d3176a087c0f2836301c21c74531848f0c7e0c2431a809d11de0cac537471d9476040c525863f084a18d454d83090656243c038456b8cda15ac31f8ba285632d0c0d882b08c7b296421b430197160c02166c63d0e3a0d8416648538336214a33ac6750b252af64e48abc977307942be866d0e5e18fc31a4b6186ea2d82061c42b018610fa56fc95d15bd2ede3fc803c976b2574469894c875f0ebc2c94bb38f2223bc03d84ce96df02ec5cd4ac7881618ba458c531065a2dba3e5c93d10ea) (ReplayFast.packedGroup 6 0xcf43458ac3036e2bc45a2860b16820e7c0ef8425168a0e8428a896b016e0f240b643a197ba04e402f81df056e337c67a83a10bf605b441b810291c32d2c4e983d906e62b1241bc3c905e9182e15b8cdf13360fac1f48bdd168220742fdc0b713ae28dc524407d968a2d7c1f48be51ad22f446b38d690bf62d2c1f5899b1ace01f46b48a1107d6221c4cd8139056e2f7467a8cdf12ba2534467810310f620dc305407d97b210c415b8bdd19be238403e8b6497b32d043af8b211afa36125e8cbd917a2371434586190e9a27bc6e58db7176e22845a04bd997b235f414d4be597ca37dc19e8aed158609cc6b3834f01c212cc5a04be59afa0a6a5f0cdcd1686002c20c861297a335f414d489d820621ec41b89268bf717ec1f5899b14220adc5ee8cdf10f917ee5e88b4115da17ec67a889d19ea04e421880e50e9a22846e5489d82721864218889c97a32f445eccdc50d16204c30c4bd19afa0a6a44ec0e50d17002c6e285588bf7234c1f6899b110e03841f480450ff2257410f862d0fa622743458aa10e7e066c1c18b490d6a17ea580c65316011d366e28dd90e992d7e5a489bf16812bc66fb833d01c22b0c1b8835e95db0fbc006879916812b0e6e58b430016184c2ac853d1b6e370a2d2c5a5167d05be04f816e94eb2d245a2802b0bed17c62f889110835214610d8394830f06b40c345858b0a214215fc0a1057d288e555831e847f017c11f49e9804200641a58473013a097c2a349b99536044a39cc0e10819095e5a082570e7126ae5a086730362212c1be805f16bd1ce65a0837d0e71168602380450b4125a64b48b4a932b22ec49c8bd0929319bc2dc4945969606fc1b6493183420dfa48ec75f16811e06136825f0f022d0a32cc0a31371118e0598a2308c51046070831f082115b6466856d116e196244acbc311662bb2447c3b10b99212e5a0805f0ce6212a43bc67303fd16a65a483cb13010e165a586c707090f6646b83d88b4b16942d4486d87ea1cb431a47fb814614fc1a587fa80270054009887690a70744011801f003619a411c4843969206a430181b4902b1ccc4a4480f9a1634240ac48058176160615282e285b324741768b428293052405882d8891725c43348b1e86c72d2c4e6890083ef122c4e68580829f2d7c0fb407d81c22d0c1b88277108602f437a8561078626ac03e817502a6014c0a741ff968a154c0ff407f80fe0d8c5a581c1128a1adc5a0477d83a21904546459182da05ec04b81bf121e214a259c1cd070d0ff65848ac2873f08646be839e87c71ccc498439f9b1e2f7a1b1c36300fe038c40288150f3a2d046be81c11b0a25141cf8b2103ca06840f181df1b1e36442128219112a145428d850d016e05b41f184b5168a0f244b543e380022a0c5a4899514c6263c25989e914810d8e4028815101e2d0c1e08363037e26640e08bd9106e274c520436386c61e746be8d85164236441f1899b07422d021f1c1c1112a223c55043a1931e26fc5a4436380fe0704399877c80ff070407083a1168a15842c88b4b100a20543ce8b411afa0dd402f8d851642364444a888f17c21b2453a8b451682017c4a280e106c61df45d5886d07c60e1c03f83fc87c72d040f283e294eb29d44cd8af094eb28e42198aa1106e2f640df43fd84d20ff21d0c815131e0e822c8c79d0b222c846be8d848b23201440a83631b1e36445a081c1128a2f9444a888f101203841358387042e207410c821314ea2d142b083c90b22266c21f4be58e5e1df64a280e10efa2d025acc9ef164928663998b7b08051e4650c87908d8b2ef43624af98c02180c18f8557025a21245ac423b8e2208ec00442dd94c6208205ac56714c6218a03ecb43016a01f416e480d83722a7a313c83b0b7d163e2b384f511462032137c58f04dd188e3118627116e3a82262c2b709891c8e0d88af88233046409647198e321c8c5aa4be3863e14ac1e3844297c30544059814e90972d040d8884a8197272445440c18182032c26b4bdf9b0a2c825eec139056e33d43f08cde97b3266449347738db22e2a11dc95f0e2100a60148773047516462c88aa0871b2d14010802307192f5e1e38b488abb048c29a855c908f211c09247718aea1dc25eac25f06960cea2b5c123108a15aa015cb490ce600aa1ebcb4b0dde15d41eb477f87da1dfa5e9cdd91bdd2ad6251883289a728c455a887c80fb01b403e84d297a3255c49b4177916605da1c6c55307192f3e52488238f7e208a3d9c99b131e26fa169c93f05a61ecc1e04a3b9496274c51d431b86362d2a4cacb450796265257ccaf916812f364a28bcb910e1e6a5e4c05308812e7e5a0805f168206b457cc67303ed1ee61e5899c85d72d141848673173e1ee20ddc309078a06ea0cac023003e2cfc0ca868515f10a5e1758296975b01844b881f6972b28e460a8a36915b21d4456428185022d2a161c19905850e365a283eb07190b8650782e0840f2cfc0cd82068f1f1d043a1477f8c7e1e3a1edc63f0efd0efe38583da875b0eb41df4b6f8de2183e5a181b105c918264c78b948a5714ac304860f10792b765b78b428e871d0c5a44ab5933626fa281c503149617ba4ecc3ed13b22d12408c8cd10223aaa4ecc99b07ea13f22d2cc030b49207e37e881e920b038c07e8a34802f064c00b8b130d8e01ca473c8f302da0c342e4c3b10b91))) (q (ReplayFast.packedGroup 6 0x14064cd8a4b0a0228da48fc1cf1681247629e8db713dd13de74384f6904724fc411403f83a200fa26ac4cf17b61352473c3751385152e5f18b4888db155c2a542d59d120b52087c329021d067e2368a12814302840cf474981c21d2219fc33f17560cea271c4e30a822d12472cb7f116e02ba468c17506121f2a467c603119d1f2e29887ca919f06a42e045cb96ce172c45bc8b71d39156e2ad840c913b3aac2a089a11689221676789f691031fe449645fb839605b20e2c0bd0389113622685fa8fb32d2c37a87d88c6b1cbc2be8634889f2d14227854d0891214e52585310bdd04a61a58128908f054c5e348378ae629323ebc7a70b2609b436f42b9968602f436f8baf0fad0ade15b8a971afa1312159c2b305720482361c81d06961b0a22ec45d1575053e0a78b40903f137c4da4813967e194c10447df910e1f364018b408f97010435547c3945e1b2426f479992fa285c26d878d8832188a041cb4100be0dd404147818f3a359c1ad84b28eb32c843d081388e9b16241e5878c8e5b1a1459e84eb8d0a139427582468d632c14500468d96861a3435846a780be2d02345c7cb167d19d65a581e10cb70c341c2423180be08c2316ca5d13c228d2311cdcb09bd174e1db8b028b9f174c5e085ce8c3329445a4413982722a5c6be8b688c1f10c457f891d1acd03261da80c88c17183c5a44099882202622e5ceb91551172675c8b52815f3ae4057459b9d6e2d4a2bfc91f0c4515ee48f8ea285f30be431144f785f23a8a164cded0591136e6f68aea85370a6c6e140e581ca370a265c0e51b89002e072800a897f196c26d44318cb6370215bc2b709950f6e15b8430827304e4265410f8ae60f6a085c10b021d10261c188e685530aa4204442d84d61e021fec3fd169510965738b4a87b30fa42e443a18a6228ea1cfc12f0b35072e1f78798830f072c0c3437194122d2a009c47f00250cf64ed83d8865b214c5a040178d6a1a9a007c00f002d06360ef818c85c71cb45bc42cb8a220aaa152ce7f00f908fe2ab8b3083f32d141f581fe83831b743ac41b78f52069627b8684819315645ac81f880ff1ad453b84f680fb01fc6b4879d01ca0a9403f8d690f3a03940648619059601f403f80c9067a18640d28df7047e35a43ce80e5167e2d040e08dc50a7a06dc12f857e847f01fc064833d034a08fc5a542cb9b6e370c0e089ee854b2f8430c88131ad21e7407281c11b8908fe59f8b4116e106960d28df6836f35a43ce80e5167e07041528b1702720b2c52c8cf4834b2cfc1a78331040d032603f8d690f3a03940e0868a80ff01fc6be829a80ff01f400581b700fa01fc6db83a1067a18646fb823f1b6e0e8419e8df7034a01f430c8b4105c62d2c1cf82a503ca0dbc40c82e3019215ec3c48cf51afa29cc66f8a18847f372c196874c80ff2d0c5f0833d0c3237dc11f8dc500fe284409c82b719ea272c66f407f80fe0dc409c8a10836f370c2ac833d0c3237dc4f78425047e06dc5a584bf0c5a33d409c8a10836f1cc425f823f04d606dc4438cf50fbe25744a688cf11a2125c21688e5168200041a5850916c2202440e41b7827206dc5a08b371acd142601c81e301f30fdc07c44bf99be0adc5084425884a04e450844259bee33d43044411827210c2201c40313110dc667a860880ff01fc5a0432d910e2844165c139056e33d44db8cde81932d2c45d893d069625743fc8a630192038451d8881110a12fc1c887cd059627944238b4900c224c2171c1e506961cbc07086c2854b371417141a587420cf46fb807d034a0a945a041a596822d2c1b8825f0dea02f40d28410816f1c5c471407f9696038412f834b0e622afc03f81e3065a02dc4f342e39b820c0a152c42b054a2d24363857506ae1042152c37101c2097c6db834b054a18b41718db711fd0b8e05e8425146201645a486ad0aae0bcc40f42a5930a02f45a487c30362069417182a705420a942228153063e14244e987088a13206c24983b70d6a246c2e5442b94ee143a208cb490aea1bc40d8837104be26ec05e8bb90c120b8c23980510821109633a855714610e861a58db700fa1a2c561825f074203842158b41084a1cc44c787031ace06dc15b8b7d19be2922215cb410966359c0db8139056e33d466f842a885b1e5c493442b93962d2a1d0cbb719ea04e4508439f873e284445d893d02720adc5ee8cf519be257410f8a63110222141c889e5097d0e7e40c8b40847f2d0c6e6841917a501fe0ef86c280fb2bc45a283a100fa1e74072800b15da01fc1d0860b167e2edc5a280e100fa1e740728cf5027206dc34586190e9a372c11f8b4080ff36dc6e185590c3227bc0db8139056e33d466f807f16be03946db8dc313de0d2c5a2826b073e37646e58371085a22740e0439f81ca36dc6e189ef04d604e467a895d056e337c5ee834b168a37bc2778925061207045a08bcb00be0dd446788d1122a20dc1f5855b0a120e7c2154b5f969618b40e04af196822d0c12f86df169129460d8895a8a7b2d0c6e5853d17a5227609c8cf512ba0adc66f8bdd1796233c4688915113910b63988509085a077c5a04837856e337c09c8cf51139182e1d0807d0f3a0394305813919ea257415b8cdf17ba22ec1a58b770d362944103460b836e1a2c6e2861906062c5c6e045fb876e148a1d0c07d0f3a03945a28aed1bee) (q (ReplayFast.packedGroup 6 0x5440a580dd01be03f451b834f149606443298045143605b218ecb49118e2bdc3a78b4f088e12a2121cb3f008a194c2a7856509ea2d243938a2304860d9409687051026088c428420d96922d3c4638af70e9e111c59f813703360c7407d855700c2052c07a86850ca6083218ecb490fda1ecc43e422b9bc60b646f04227804600842324133826604d427141cf8032006c23241378846038c0308557026e2d240e7871306ea2be411380b91692231c57b8b4f0e9e1c5440e422781c6018411f8b4306ea2d2457c855706ea211c4438061118e2d240a58af7169e1d3c223844302ea0f3c0d3876b168a263c5d6811d0cee25945598a8315020c7443283fd137a265456441cf967e07345a4842301c601842ab814b118e2bdc5a7874f0a261d6a07acb4901c6231c57b8b4f0e9e111c07a81cf0e2a2be411582270e8503d62ab80e3017203d4236822b0ed5144e59f8653155512a659f868500c20dd411e4423884612a43fc8831007a2d140fa8b428953018409b84230952077212ecb490aea24b412e41dd918e03840d08b490f662bdc1968b4f0e9e24b412e89710cc219c41158621025a055c0aa8b4d063e1ae41d8818d03c60c340ee44a98846073459f4423884620c45a28803176e07d45a1442380c2108c401832d96921ecc46380e1110e2bdc4208a5506e62d3c3a78a81088e219412e8375146a28dc33b89e502c60cb45a189950a91108e09b8803063b0384443806116921ecc3778b4f125a097433086710cee19541ba812d108e055c0a88155063e124c11e86b917190a5e73f814285032d2c4638280826f04dc5a588c714ee1092145c9b30d9105060a08512842b0a4c145821484bb1dac18f8422840329fc221413784d604da0aec941155e080209bc13702ba050459b8297167d04de5828061166e2cfc12e893d10ea221c41c8b49026e144c3fc8bb716861bc418e84a312fe143a18ec93d118a1edc2fa831d0d350bd65a2856714520bd212ecb3f110e09744b74297956212a212ec137052e0972289c13715c20972283c90f068504fe49c8957121a177a09ec13f027a24da258c7ff0c5912a649e88871159049e53b812688cf01844b8814e88c319a431f886c85330dbc5a4829900c22ddc0f3872288b721dc5a2442386ea038409643d58ada3b621cbcd850eb10dfe1f584530f9506d607d81b4865b159c53187548653230c4458b76853324ac026425b919a17220fdcb9906c107be0fd81ef0479091657a868083fb2cfc55888750a1e271c53c81fc82873a1c0a1424195fe25f20fecb3f0d821bb20facb490dfa18620e8c6bb02da141c0c985c682b7155c05e86da828b2d145a489bf00560fea0a1c57b0b9504c60d985e0809b01343d98b48823b2adc5568aa28223159c2ab88a281f339fc67a8d67167e23344088ea91d56203c297845b138205da060c4a90962050a026c7ed149201344ae88351686040c52089d30fb101363f68a490f7e0dec0308adf02620dec0268b3f01821fb44a98a4915be0184070812d028619440fe811d01f21cc4195887d070a2d2207cc0b90fda044407c881d096e2d2207cc1d1008e04dc3f689531492044407c89d3037e29d452089af12c903e607c8119169104c65a580e1025a050c0e88397026e251208ec5751691046637784b712d1044643e8a5281831fb439781e514922b7c030857d0c7e0384096814303a202e409b80c102fa0ca454540c190f60b8a026c32d0182275c0228a490fda2a444a9846709fe144c5a5804d0fc9030652487ed127e01840608119104e257441a882f10462d0c0fe8137022214c408e8131133607344c78945143e22bc3bb8b4502fa1a3c3038408826314c452487ed14710466030837b023203063f68a4906f601840e680c1104e257441a882f10462d0c0fe8137128a0dfc4c78b450e462d22060c1cd14921fb41bd8061065a2b7c12281450fda29240ad837b00c22b7c1ea80c107ee0fac1f880f50a3a2d140b6812d02fa074409b8241053204c43cf8a4103ea26bc12d8893154503060e680c116910f561ea87310d050f560e680c1169109161b68a5516921ad453f823d088e09121bfca490fda1b2c51c4245848a1a12196c7b31691090609b889f13cd07463f6893f134105160e8837b00c205144ae8b4306fe2d220adc15b0282208a0a2c1451336191c022837b00c209040a28561131e2d12120c3d504820cb402143d586f601841ea898f16890cb60598862828b05145a4424586f602cc431414594921fb456f864703a201141bd8061047a280419680c107ea010c3dd8144818329243f68adf10fa040c51b8b9516960dec030823d0dde0514500824504821a144d780c5078e030405c883b009e108c4038b8508c2194c5264807900e0ca2500cb45079e2cca08cc11102311e4e4ae82de852f0a5c3c949e795c2096a4f2cb45079e158459943d583a20f520dac0bf0e2506a64af895715b105365a486030aea06a437881b4816302c40a8814c93c3292c2968a3e88ef2e8439e447594fe11dc23a461d8d6a187432a84b493872d0c1be8b8e906f124c41b49b793a62b9220ccb431b9a106432b49a182b22f3a4a6c419142d24c63258a25123114e629c8ee51dd90ee64f183b88eeb2d243348774925b2d242ba8446924f2f5c5a4860116922f6c2ba84428a17266c2b3850b1469) (ReplayFast.packedGroup 6 0x3845a48b4b0aea1bbc4968bb706ea211c363898502b1056e5a58171070905661ab8174829300f42788b48827f221c4c7811d127a2d2c5a488bb10ea2ac41ac815d0a1e271c5828ab914f221940818a570e22238c13580e10b420d2c38b8a4b049a275c1c24049969200f45a5857500921cc413585e880932d143048b49007a2d2c2ba8b3f0dde09ac1ba8187166e0734392871b0a26152c1c28809090621ca01ec03d03ea012207dc0450ca60ec456840df87860e32062c0e308d902d635d87148163274c0a440659692078c40e86bb0e8500f65a2813f00ca272c01e406593a6019201ec9d3169228c4024815b00b200f425b80b501f602c205aca31110e01240d8803d096a242406f827a816309cc36f4065968a04fc0248149009204fc01e8065047e2d245a780bd01de2ee4236876b045a016425b837d036209cc06283de80cb2d145a48b4f009200f4070898f0162016405a80648293231c0ac8609169212dc443893d0596052405f80bb0cf620740df817904e607420acc6090a622d241b78b4f0dfa06c4484891b166a11f413b877103f225c42de85af177a00c45db82e482930dbc37e81b108a90196024837d01c2211c4c78b490dfa06c408180650ace1b7c0a4876904e502d603280b4828b263c59c40b5931e02f446387ff100225140df868d00020ddc40640b186fa211c5dc80bd16921bf45a280b1016a05d4421876b07a22632024c13f00922d0c5db8af716920f3c33988c700be15841ba88630166038442384930112210452a86b5040102265a48575095d01265a28b43007a2d24044804901f62d0c0448049168a221c5a4803d096a037a07dc887105203ec463869b146226ec23589db11ea240207dca83037e125c3c3402780a2009c09640df910e231c51880df049621ac44d89bb129e1fa420f40df918e2bdc4db88eb1799012607d8089168a00f45a48b3f033628c44148a8115061ad43298049007612dc0e6873f01bd01260df81b9092e012446540fb81122d144e58b3f06922d140448a310aae231c5a48af713f22d0c0a28b3f01f6118c0e6819b0a66083c4968684811302245a18bb7027d051623e84810f4d04fe59f834f008a1a1a044cb490112155c0718375096e2be409f881d170e08b411489d3169e0e5209fc0891686200c5a484b70a1200f4062caf7110e038c1ba8b4915f2211c2ab87c7168a231c4c789d3169e1d3c223844302ea0f440d3876b0dd225c43a086710bae2a0c5408a61028a06241fe8b61031a0d4c0b680b909c1022e363835681132d0c5a28065969203841ba8847118e2bdc4e9874f011207341988313064a2cfc21581dd169e08b411484470ed61d0c0ba831f103a111403280908113263c4e98b391692231c57b874f01c20dd4423808b131e274c59c88c715ee1d3c070842b14ee1b4c0ae8a7b0f062cfc5878351069e011438880c512722cfc1a7865510ba1f140ce824911c6022409f40c5896a1e2c55389350fa6040c4228567134e08e445889270dd60312045cb4f088e022c443811d02b22a0c5408865049a040c4ca8a470ace298428287c702ea1dac33b8655027905664438b49118e2bdc4e9874f169e111c0708375108e1d043b5898902e904f636389e281bb0d3c0228b0081172cfc597834f008a194c0cb856b09ea2c62044c1590949013673f864a807b00f45a4808900c201340c789ca809b24fc463804d027a2d244f5806114b2022c5a282990ce60f3c5a182f505a6265c451403d807a221c04481911692018406e818f0f2e231c49e81b5150614440df8937105e074a0fcc887168d074e405867a836b12dc07781b5103a0c9423f80bb0a4d06d60308887031e0dbc0d88bad168d0646044803d176e2d0a0c7cb450ce607e207acb49078e18042e0403d95ee2cfc5a480dd0112018446389d3169e1d3c223818f069e03d44638089167e03741a78b4915ee274c3a78b4f088e1fe401e819081eb2d0c5de836f0362116c23380f502f612dc48f8191896e051a0c7cb49118e2bdc4e9874f169e111c59f81d3096e0d3c0a3cb3f0a62011432981910dae15aa06ec0dd01122edc5a18b490dfa18645a28608826f266c55040dd81ba274a07ac797037e2d1a06ecb3f0112018421183330ff220c45a280dd16860d3c5a483cf0ce622fc02282f5020619ac1d0899b16a2211420b869f14060c2206ecb490dfa1862045c329072102264e988c701ba24f44438089009a1e6a044c0dd026e0224030823f16860dd446383331692155c38980b901ea2be4096815702aa2bdc3a78b4f088e110c18f84ad079e069c3b58b450dd2022c1b9890907fa26f45408145910e1ecc4328677023a26545598ac881171a4c38c85cf01160e2207ac42b14ee0514538408981ba018409b8b490f662cac463833315ee2d3c196874f0d2624b41ba812d108e054418f84930b9e0224198823c81bb018446380dd009a24fc5a48b3f041a03d409e88c701f6155c0e687ed0a2a06d41ba872b0e421cc43718147047a13ac0df8685078e167a07ac7ed09a5037e0bd816d031e1aba06ec0dd0aae0184071814b167e03d45a488c715ee1d3c5a78447095103765a488c715ee1d3c5a78447167e01843d980dd0ace2e044828a35087220040df824303a61d043b5831f0829037659f81cd16921ecc4638af70e9e2cfc030831d0166))))) (q (q (q (ReplayFast.packedGroup 6 0x29fc35a88c711fe01bc59f893d110e047434d8509073a05840a0849302a601043d6414196862d240d885bd088625c433b83d10bae19540a085dd033a174405e83b104e6270a01dc8030076017c5a4867304b90466329845c807700f45a28a5d1392263c48287bb00de2d245a7811906ea194c0d28119168a0dd401e898f14ba272448280fb0076075a0d2cadb14960694037865303e62a1c09f41a5834a014409f41a58ca607bc0d2823c83af07343988a84823304645a4867300be09720dac37d00be10a4020807904a206d42b48551086a2d542a286aa836b1034175899b120906a6071855a823300f45a2898f139229744828b49169e06a45a2803d0232272456d8a47044a263c0a28b49169e29744828b3f110e04745a188bb047606d4497837503ae211c0d98493072a110c4b883d10992130c2eb80610e2506a61be8bb9108e05d40a6876b07a2130c4b88a691661046608c87310d8904665a4803d168607a40d4880111f2142408c41a9807a2d145a188bb00de27245a48b4f131e29744828b3f110e047449e869b148226544af8a43148e13e4197823b03522c2c2ec8605055a14c42e7819d11c60d2c1ab82b504aa126c1db88f685271ad42ba87dc851f1e845ef428b851e1732140c0e1082909f60208453083509ee32a867682673bb40998afa813304e43d0809884bb2d24377825c830b09940c242779cfe0be2132c82b0c89095e7798f08849f3bc431c424b9de23c22122c3b50c25002e005855884873edc18342399f6e0f820b1ca3502c628da0c7c18f1691020630185cf01021d5a11ac7e111c107e633281f881bb073406e421594c60bd2086c5730efd042e086810a81bf037c5a242018e9a2d220e5c1fd097d045e08b839e801b00340e541fd856e10c20fdcb490b7a182c2498311108907465a4857301c600f41b18a7f03a2219a0fbcb4b007a27340fb41c1969216f40e085ce83ef2d2401e8363169e29fc05b41d98ae619a41004127812205b205bcb490ce607ea04cc099164101be01e828100de1cc405b8127007a1eec5a241c786f61e4a05bc03d050201bc07183eb0a6202dc34a88f1090e2dca093c03d016e0a0403786cb016e2d0c01e834f00de03bc1408531008a2d8c15982930e6200f40938b49050201bc23e84a682bf102c31b415d969216342d440b7807a0a04037827d016e2cfc5a2815d0d6a143a0aecb45007a0574140806f0e622cfc05b842b00de2d2401e828101de1bc40e38489090e1b0a0aecb45016e00f45a1815d0fa207f20aec03d050201bc3988b4300de057459f888712de011c29680a3069614a20aecb3f127a01bc0778ab110ea221c0af896f007a0a042988b05008e0acc10a81f702ba1bec4bb8a150d610576023834b0e2d02de05b8281007902de0378859007a2d0c05b814f96962c441b140b785c601be05b803d00de222c446894902ba297c3fc87cf03b101be05b8b4300de263c5a2814f13562d220aecb4511422d0a0a7c03d050202dc037899b131e2cfc558868b16922d1402f8b4306fa06c4339884b046a093c5a2867316861bc40d8837d04ee077c0f1832705be05b418487b880df2d2405b8b43007a08e414086f103622c7c4b8837d02ba01140a789ab00a22d1425882451002128c25a865513922b6c52585f1007a02dc5a1837d05021bc40d8806f048605d2122c03d168a0892121c265134505765a1837d007a0a0437881b1163e25c459f8ab114fa1a2c35a82570a4a031c13b82db05be29aa05bcb49016e222c01e894913c902de5a487b3007a090c45d848b016e017c1ba814f036623ec4a489e4816f08e458f815d007a27245828243008a22ec5a28a5d044a2ce43378adb120a09fc2dc8a4b10de0d3c49480b684872d2411c8b3f007a27944e38948847300f411c828080df2d0c037873c84731cbc1218b490cfa161c32388b907e608e2121c243167e027a121c72f007a2d141218b431692161c33e88bb048a19bc2dc817d06290926295812c84872d2433485870de206c4063852503ca090c132837d16921bc40d88ba10e79090e426808702e908e63978b72815705ec2fd403d807a02ac2b98b48841f274c455420d8dca20f443941f98dee158a0eec0b9046102ae0ee88c701c200f44e981f914aa29fc10680ab013e2d144dc84fd06ea03343e385670872040c4008944815700f40ee88c714aa29fc106844713a603840f28b3f069e1904055820f1462093452580450ad5083e01e8b49168a0fb44df420d807a2d2433482018c7e2e8a0fcc03d0fe907765c9803c83a7181454741d186fa2be20daca7f0dde29520c8c35508d1063e0ba83c70c4d063666f871c8313372c32b404997520ae201ec03d169601240c48b490dde19cc4018bb700be09720c4c02b16922d0c2b8836f04ee16343bd8add02d9061e0e5840882e31d8c459828a82933b940a4415b8ace154c08141498cc6052477841599dca18e43178ef1081e3b3c0a141498b3622dc2e44147967e0114329814707d614c429a4049807a2d2c5a281490e62182401e804902920ccc1b78847169609dc5a486f5017a29bc49684728293012401e8b4b16921bd42ba839a82332d2c398847d0aea046207dc3f101f504fe363813d1575012601e8b4b009226ec5a44049968a00f45a481490656056c0a48317007a2d145a18049027e) (ReplayFast.packedGroup 6 0xac135811f01d6039c204411f805e1f6a02bc00d169219cc25783cf00561bbc32f85fd02d2102407385e5016e0104091811f0e6a015c2a684cc81972d140658b4904d601bc01789d301c20dbc0a3803b02822a045418a0d0e6212dc1d14141931e00bc0708b4904d60dbc0a381b113fe1bbc4b2897100ca0d7a065cb490aea00ec5a188bf00de23045a289d301c2263c4e58a6315ee2d2437780cb125a053439787310e4a1c6c3498503028a17bc03c8a47037e26dc4b28b0f161225c455b827f069a1dac0a78169069605020a7c9d3131e17bc57b84430b9e16f41e8819d0366238c1b489f30c2e28320a6c02f01c209ac3ed414783621bbc24288050c0d05063d688ef109d032e01d88bf131e01bc53189d316921bbc43a8ab114ee032c3978731029a20cc03c844311061f52065c02f01c209ac3ed406f805e01bc1b780cb090a120c070881d06bd032e1358385169101be0a78485090601bc01585fa80df053c23e8f0f005e120c242881d13ae00ec5a188bf028e3b3c1358b490dde032c6fb8b4514c6263c52780e1147e01e466f83671cfe292c03e806f0d6a128c0b5872f0e4a1c6c3488f8d028205a40be41419ebe3a4c22185cf094212ec77c8ee51afa02c4265853d164a09dc513840b0c5e0bec0a089070e1e2d9c22f82a1071105ae01787da80df053c4eb847d00762d145318e7f00fa293c66f8079131e3c3c5a181471d9e2d24377802f019637dc0378575125a05ac39786911f1a25944b88d7d0162132c29e8b2504ee102c0b7816b0e361c940a78b4513ae263c23e803b14c628fc52580e1149e2d240b4817c82df16f40c28f5f08860f4425084bb0bb61dbc77c8ee5077a05dc31785d505f6359c0a084c5120e2bfc0b7870e830b06cc50688bd06d105f617987ad00720c320b7c8a5052d05ae01780e104d61f6a037c03b08fa275c5318079131e22fc5a486ef10ea2c14558816b0e5e1a740a6806f088625d40e9416b805e038413587da829f09ac1c28b48829b0f441e78b45131e18544e888d8828f0f5c5a440fb81c20e1a065c79d1ace1c0a058c28f056d027e7c6830480df040c3f9806e80f31fdc335406f853e2ad2030c983037d011e4c188f8807b14c43f18520807700bc1ba80e100760d2c1ae403b807a20240f1871b0e4a2d243778689007500f6017837501c20daa018cb49079a1c54018860310b500ee5a4837501c220741e68715049200c6114822d0bcd00be01e802f00761fe452f8031168a05bc04f8b3f008e00bc0188b45013e2cfc32083ed0cda05bc31a40479696053c5a18363169229fc4dc81b104022204065834f028d00c601e803b0f9e297c3fc802f1392011c017803b00621822023cb4b0a66053c35a8b4306c629fc31f89d9074226941e8898f16a22a7454a879702d500c65a4857d006100ee401802f169219a401e89c9169e027c5a28a5d131e241401d8225096220045a8804703621494378896d018e180c18f8060808f011c017809f168a263c01e803b096208944008b4311f22d2433e867480c3130c58a4047805e027c01e8b4500de27245a48b4f0076263c258822510022d4431f804707621b1c1454047805e19f4589403b807a00bc4e48b49169e00ec5a1803103a100ee017803d13922d3c01888fe8013257c004403183ca1182017c03d0076297c3fc8031020627244cd87e71496245c023803b006218245a28b490ce600f44e48b4f0f9e297c3fc8103122a05f44cc8b5113361f9c5258917176e23240708b4306de003444b815d03621bc44c0802f0ff223245db81b1036900be5cd816d05d6182c184805708762554020802e808f2cfc3298045069e08140cb80e10ab900be0178078806300f401d803101f6011432980610a621f3c4e480ef069e1b2c06e837316a215bc0bc855d0a362a22018c03d007600c41bf8b3f176e01844e48b49169e06c405881c700622d24339803d13922d3c01d837f167e2edc03087cf0ff20dbc023899916a223245b74047967e221c49e80ef00761fe4030836f006200f41bf89c916922d3c058867303620fac5db853114be2af406581a9155a2a8c0b2849f008e21140fd86ab06a60d1c37c86e708a102c65a481f70de202da018c03b007a27245a2898f074e2cfc443811d176e01845a481b10062071c0d44031967e01845a481b1007a27245a7803b0a6202c413688c716961bc42f681a517722ef4264814d088605d42d385af006102c65a4803d13922d3c5a2898f074e221c08e87f90d3625644b0832f030a232439880b10635071e13688c7169606d6378836f05bd06a63fc869b12b2258419781850dfa23240e341a5976e0dbc16b418596962c1c1b1406180762d0c5db8b228077018401d815100be02cc14041419ebe2d247b883d3030901865a2803d0076263c4e48a5d120a1eec4c4403b807a272401d8b4b11fe14cc1b1837315022d0c35a8a7f169206c4374806103ee2e64339875702a606a42fc85ff0b7206d42b3873880c300f401d89c90a662d2c540837310ca2d1452e898f0f7624145208a4b028201841a78a8680c300f401d853316962a044e4837310ca2d1447f898f14ba089435a836314fe2d0c5a481b1092616f4221897107a2175c030823e828300f44e48b45131e00ec2998b4b15020dcc4328a5d1482291c5218a4b120a08943dd8b4906c6)) (q (ReplayFast.packedGroup 6 0x1c94041410b813235f4263860f02162d020fcc2f104ed072e59280c904ed042e4be87a10395020e1bc810a809f020c11e804f089507de5a489e5168107ce043818e83df016438941eb89e60e3a0f4c6470b1222e2086c1eb021900d65588034813302645a041dd803e006c5a481a70ee906b60be8dca82ff162c0bf408796822d240d38087072905fe0d6826702fd00a65a08b490dfa06c40be8028817b11cc05e41d78dee1b944894027804e2d02004ca670011074e501818e83a33b94207870e839f2d2c0e78598817b02f437e8a6e839f306c2ca41c796920f3c33985c083771d7c59f41b780562d020dac2d90ea50576277815c835f221c55984b481ff0bcc07f881d0fc628b20d4c95710bd06960c982670b8d068e4fe85b0832f2d141e785610891062e5a285f70f9106165a281bb02e901765a2867300ba10040ff417d8dfa097c1b781b105d22c720bbc63f106d05be491890282d736dc6b382b71b7e2cfc0e581a3142e13bc6db8799142e05763a3817082b73bb40e78afa82b30d24259414f879225aa079c37501e607720a6ca83037e1fac562414983361bfa0a3c65b169504ee4e98a9b0af21f040df411f84d21cfc35d888e81bb36dc3ae84ed0f8608ac49287b4818b2e243c682c8817712dc0b640638aaa07e201dc9df11b900c65a58b11018900be05d81f5005e2d144c78031069e073401d8b4b13a6038413c8063028e02ec01d8b4b00620d3c0e6827906da1ad45dc836f108e03740ba402f817600bc01881cd12f103164e68594817702ec5a4803b168623fc1e7867316962304018834f039a03144ad81ad034e0db44e986b515022a0c2238443023e22fc3c28945122a056c09d81791692256c0d386b5079e110c0d6820306fe20ea09dc5ef046a040c52580450ca6085402a821d06c2084442285b501ce0e0c20e40c580762d0c5a588c114fe295205dc13b168a00ec5a58b43118200bc018834f0176263c031836d13a6295435a80e114fe0dd442381471692124c38a80c4828f1f1c0a884f50222011409140c5839a0dd401b8b6a81772d2401d8b430176051c35a80310ca607340cd80c5036d051e5a588c106d904ee01d8b4316962bdc5a4899b168a2304018834f008a03740a3851b0275051e031836d13a61ad4070874f06ea111c42381750f8e13d408888448283115c1f3413b805e00c439d406396960db44e9806281772d2c4e98708806302ec01881f5168500c601d8b4b00621ad4460836c817700c459f803b02760dbc5a586b516921bf40d8836d1182097c16f8b45131e15cc4b2897101ea02ec170413b80762d2c5a188c100621ad41b64035853e12d2018c03b169600d45a480310ae219cc5a1876b11822bdc4e9836d0e9e0dcc5408447023e28344f2412b94ee20ca08fc0e1063e239a018c02f023e0dbc01880e106bd047e01d8b4b006a274c1b98b4515ee2d0c3d38a81141a2d24460874f088e25ec070898f0062047c3e381111311047e0178375108e2d240ba834b06ae0a541c3406395022a0c5064035805e03bc018803506de0d7a01ac0c500762d2c0318b4313a62d244608af70e9e111c53b80310069044e2ab87c681f32da42628cf5041e337a062cb49096e0bcc284809181de1cfc0b68203012100d65a484b7005e0d2c17980c501f20d2c29880ef00821f2c01a804b02da025c09540f982ea124c3b583570332069c15382950392088c0f640c5869603bc3b3838680c700ec03180c50ae22d0a031c02f01de00c459f803b16962d1457b89d306da0dc43d3826d08f2205c53f8b430e1a0c2c5a481b100c503165a588c106d9018e5a58af71692164c43c837304da296c28c8062817333d43c481ca80cf0dd45cf4063892e25944b880c7141d00c601d8b4b03c62e9c4e9837302262a045a480630dfa15c45dc8b4501c203145068031108e207413980b908e629ba031cb4913ca00ec5a582a51cfe00bc6fb8d670f3a044c5a1806313a60dcc033881d02f624540df87c119be0adc265853d164a0be40ef84911e1e23fc6e58b4907a629dc7af8f71150207947c68ba7141a33d43c480b903fa08c44528e931d0e289c4728e9d02b20bec3218243055e08e41828f851322241c0a48d7d01f103160f18ba7096e047c40e406780762d2c5a489d315ee23043a78a8106e62794018c447174e0384506803080c700ec5a58b4913a62bdc460874f088e23fc54081e303be080c25b881d02f606fc0a0803b1696274c5a48af711821d3c22384b7103a077c0f1820301de051c01d8b4b13a60dcc5a484b7103a05ec48a8ba703ce0c3c0338063018a272c3c2813a828f02e42934141968a0fac5cc82ef11a104ee3cb851f0275031606285570ed608b4431411380762d2c4e98af703ca2cfc1b681130f4e0dc4136896514fe25c405dcb43174e2d2415881b10176019208fc0bb04ea1bf40d882730b01032e003891280df08e4157403b8076200a02bc5e50811011e35f818a807700ec065802b00de09ac5a4802f06de15c40ae869f0922051c1d1403b819600ac037826b169200bc01d858d0d3e12443ed403b80762d0c45f806f0196274c08f87310e4a1c6c350804702822a0454181bf0f0a24543e087d300ad0506037803b13a61cc445f80470d421c6c39280cb16921bbc0d781b311820da448a85030bde292402b411f8196) (q (ReplayFast.packedGroup 6 0x2d02031c37900c503362ab80e106962d2433483750226152c4b18847025a099c596818e81032d245a081e50cd2021a021ca7f131e010c394871f0c562dec5a080e106960dd40ee8251019a152c5248080808703841a58b4914fe15cc5a081e503ba111c3a48375063e28c404080cc807f010c5a4803f16820fcc0f4403f807e2d242b980e1026e010c0948a7f1682111c0938b3706ea0c7c1348872824f076c0878609091d00fe070813714fe04f40cd834b080e10141018127007e2d0209ecb49008628ac5a0403f8c822d242b9803f088e178a09bcb4902fe2d02093c73f024d010e53f8007025218c4312861f0c56011409e8137131e076c1a58b49181603844bd87a9027e29245258042827f2dec399802f069617bc51f85671312212409d8319121e052209ec61f0696066c01f8b40826f2d240ba83c7092616fa094c1dd1681049643988470321043612f873681bb099c53640af9b6e2e240ae80c48103027422240758eca096c05782fb04ea09da034c29704220bec06e827680cb0adc379802f1b6d009e04e81510249001e0138007131e2d12013c02713762d22027cb3f16aa091c3268208804f001c5a28ad7004e13f45318a3504d603f4027872f0fb62d02027ca7f15aa00bc0038b45004e2b5c27e8a63114628d407e804f16820d2c13587db0d2601c434f896512e217bc5258053925a1dac0ba8a86809f200c5a0402796822d2401288090cfa0784118816c804b001c5a28ad515ae2d240278053168209ac1a580e106ea0e1c1a080270a1e1a7c012840280a72d04401404f9682200c56a8007168a2d044048b4914fe25940d089710aea12d44198655027a24b418f80e106ea0194114812c804b246c09f40079692001c3398b40800f001c404838300562d02003c00700d2158402780251681013e00d801d167e0d6c3b08b40804b29fc5888069000e2cfc0158b49101200dc344830d03a5001e003848509062d2408680070d42120c13580250342221c0db894a804b001c352869700d22d241e78ad514fe04a40fb8ad500d229fc5a483cf000e1a5c35281290612121423e8ad70caa2ac409f8041004a19cc5a04025804a266c4c78196804b25940128a4b09ea28fc4d88bc8804b1aac1c1802b1681001e0348b4916220f3c5668ad515ae2c3c5848a7f00ea013c0408a4b026e14fc0b4869f0d261c940948309000e013c56a813700d229fc5a483cf02d21a7c3498129061220cc558899b131e2a9443f85bf092616b42db8024800f07dc32a813f003a001c333899b131e148c1de8a0703d5001e2a2853b16920f3c2df8705000e1c2c0a28197133613d4029844083ef0c245a483cf154a2a8425a899b133905a656a826b16922b5c6058506811b023415f413794fe2d24135872f0b0e1d2a040ca7f169209ac040872f0b0e1d2a040c04f15aa29fc5a48acd005e0d2c135806916220f3c56b8b0f1612302c2ba890f0686011c3928081077a0edc094830902ea0104355899b0cce12e45508089155a17f42da86a30f5e108419784e9000e05a426b408195aa2d242ba804f00d229fc040827d0fde195409b41698a9a1c12094cb4906ae26a45588aa4810302dc5a0404f810206845a0802b009e04a45a081a1069609ac1c3404f96922c44027412981ce0e0a040c88701c201d41a5826b00d22d241e78acd15aa2b5c53f80811336199c2ba8a030b7e04a4135872f0e9504a653e8aa10caa0fbc02383e90e960d843928a91008205a40948a0b02da0ef42c2408181c201d456a828b0e5e1a7c34983210662020428781f681032b540348b4914fe0204147891b0c12009c09f428f95aa01a41848b49079e15841c7899d0c361132145c26b169229fc2ba874a80eb26ec5a44069869600bc04e8b4916220f3c53f80750d5201a203ac4d104d61b1c16040698d2e01d4034856109a9035606b810701a909d6483810183a21d947728274813f027c080402f805e2d02001ce93144e3b3c7728765052e081417d8277120e1c3c001815a84f32b1c5b38278813f027c77d40d581aa2d52021c84500850436397810c8503120c1d8877884ff2b1c0a1827985f61c3c13c427584ea04d40ad4279920e09da0f5c3cf0ac207aa13bcb491ee20f4c037414d829a292421940478a8a193c38d80468497121424c418182a609da0adcee51d9e1c3c125815b030109de020845316b908c61f9823084eb3b3c0a1876502673b3c387824b026611c2139c6a70295099607088e684af2d6c29c825684bb08b415b8cf5147a337a12ac785112109462f78a3f019a159c424424f942e225411f4249968a014c5c84243931e2984081423f8482253431184da84730bcc05d40dd920e1c3c12580dd047107fe7498afd03fd08061ed8099099608043d081fc84770b541ea422b8b06120c1ec404f8dde0f3c5a0867306ea017c2b0804e840b08144ee80ae813f3a4c5a28ecf02020f9477c875d12621972037c99104ca08ac04f806e84730b541ea8eec8007000c56041ff9cfe07fa11ace7f07a901563398054842b1f8419e8ac480ab015410a423189060ea2049c47f04d2024a033cb4103be019a058c3db01622d02116cb4108220e5a04fcf85013d08ae7c68242815f02bc12742118816093a102c0af0c6d07f60fe830284032bfc18141ff8ada17220fdc8cd1db502060408b488107) (ReplayFast.packedGroup 6 0xfe6db803e812b03bc1fb803903c6170a046c9bb169101fe35b8b4080f70bb40da8b4280d702340cc85ce80cf029c06c810916a901665a5800316e900de4f781ca805b2d2c469800313a6073a003c7ff100206fc46984ab0007001c0018b49168226fa005c73f10aa05b2003c9d30016001c6058593005a266c02c85ef110a00bc01b890f00f636dc0358f5f1e1e000c74a8b4516223b945878b091cfe150403e8a49148627b43148cdf1df60f6c13c80e5144e019c3b68b3f1ace0adc4f78b251bee2574443821f154224ec385406796920e0c1798b4080b3000c5a2805901e62d0202cc003168a2d24033805880f7000c1f68b4480d709a4133805980060e0c5a2403f815e06ec06240378016001c4a1402d94fe2c445a48003168a0f3c2a9802d13f60dfc2498b41168a037c094402d800629fc0168b40806b0d2c59f81d5040d00b65a28b4900ba2ec44ad400b8d6a000c5a28a7f00162e645a0400b805e0d2c0058acb15a62d245888003168a0f3c0038a7f005a00d40ba809d00b2154c177847b006e151c39f8179164e00fc03d806b099d0166005803502ea00b41a58a83042a03844c2403f869613fc47e403780da2cea01ac035005a2a045418b4900062d141e780190f0a0c2402086ab074201545a04035933600b41a58a8115062b4c5a48b1100062d141e78a7f006e00d4056847f080205b41798b40806b053401a87850a1614045d980e0806f00b45408a8300162b4c5a48b1100062d141e78a7f0f0a142c4fd817506fe00d60058175005a2a0c540878515a6266c5a48003168a0f3c51a8055168100b60058003168a0c7c1328b4080172d0435a8a7f088d000e53f8b41005a000c35a844680072c440168035005e000c67a80371ace00fc0678d7d16d22cfc4c789d3000e302c2c98965156e25c46db879d01ca04e44f782271e1e002c5a08b49161e2c2453f8e7f15e62ce44fb8aef147e23b429b80f511b6090406281b103f2033403a4035800633d401b8d67007e033c5888d7d16d22cfc4c78965156e25c401789d3000e302c2c98db70f3a039409c89ef005a13b4787800b16823b945a48b0f161229fc767803516722bbc7af88ed0a6e03d412080c503620bc46e584df136a15fc73f827e8007033c588802f007e00dc59f898f13a603847878db71ace1e74072834b000e3b9460582dd14c620c42f78079114637dc6be81bf19be164c15b84c5110a27bc0648b250006263c2f789f68007000c01a81271cfe372c17c807e805b038401680cf131e2d040038b11169229fc02c82dd14c6274c2f7807913ee06fc3eb40699146111202cc02f01360dd4051834b16921b6417981250142066441f80b50576078c02c8095047900b60168df7019e263c787802f1b6e00dc6b3879d01ca2cfc5a0803f0696001c5888ee51692302c767803501c2274c03481271afa372c07c825d026e045c06486f3015e15fc73f807e80d3302c003803f006e2cfc01a80cf13a60384767802d1bee263c787802f1b6e359c3ce80e516822c447728b4900062a0c540814d141a337c30882b70172045c1ba89ef0192211c057857f00d2097c05e40699b9639fc03f4003806e2cfc067898f007e04744e98b391816001c01a8f5f1d9e3c3c0178db71ace1e740728b4116223b945878b090972243c6be8e7f0a6e23b407c825d00fa08fc12089ef17120be40348dcb04be07d45c58002805b033c4c78f0f005e36dc01b8d670f3a039459f8b41007e0d2c0038b111dca2c3c5848c0b14fe0384443842b023a3d7c04f842b110e2d24070834b01461b6401686d9169203844c786b515a62a0c540883110ca28d41ba8567108e21240ba83b904f61daa016c4b50caa0eec29f8a31005a1fec1a2809b0d760e0204fc60913a628c467a8b3919be18443c48375128e02e40fe8847029202bc3ff8801037e35f40d7890f11da0aa404f813f1b95027e0178db70f3a039466f878903fa002c178857f05fe3b3c5a480e1035e35f473f88ed1312050c2608175042208ec0d382fb1dda095c4ad809e829304f4126413f84be0c0209ec93712ae0cba04fc09f04ed04de07289ef17a61b445ef412784be24ca08bc24f047e1bcc0d686c8819f2d045a481270a1208e201aca770cfe045c4ed8034812700b43fe809302e901fe7af8db70de6093c0344037806e001c4bd403780fe2d0401b8b411692302c06784b7131e274c03940cf9682302c09b802f0e7e2d045a482f302da1db453f807f039a0244329813d0b3a033a09ec4470d0a1ea209bc98f13a601ca03fc9d313362d0460580730a361d9c59b40738ca607343d480e103362d24039890f00fe05344c4868480e7194c01781cd0f5203840cd834b169220b4342809d00e61c1c15d811f11de163c03689cb03dd02d61348b49016a1cfa092c31f024904a65a482ef0d9a071a03acf5f144e3b9403a412781de09a404b847f0b8903366e5881e80c700bc39f85908087025c016403f807e2d240ec8b40807f0334021898f05ba298c01f8b3f005e0d2c5a48c0b14fe15cc31f8a0501c2274c107806300f206fc48783570aba010401c8abb00e2047c39f819d00020f3412a829f03450336003897a810305cc3c28ae280c718cc318834b07f20fcc304895080872d2402180630ae62d22031c063059a010a031c06314fe2c440218081019a)))) (q (q (ReplayFast.packedGroup 6 0x2345a180f18c122d145a080e78456003406d85fb103a23cc0d581a481570bcc4cd8915050202aa06fc16709f5036e073824a815f261405740d3805e27a424940cd8fea2d02061c01f00360ec40bb40bf833a169204dc09b10322d0a04dc08d03ca0fd439980ef017e18fc4e98a8d013502fe0468b4a816b1fb441240b382a6215a057ca8706ae02d204fc08d1696274c04f81db102a099c1348679011a2d2c19c8b4300061ccc07783370b321df45a0409f9682027c0468b4a813f027c5a18818813f274c04680590e660fd43be4095851a1112049cb4b14ee016203dcaf30006027a03bc0e1108d01b60f281e7039a04ac59f4013812e004a023c1d102b500a60148b40807309ac5a5826d04be034c0e74029969200a43af8b3f1b22363c1298bbf1786011c36483c700da01dc4e9807b00722ac453b894308262bcc09580d9124212d45528b4314fe266c4cb8b4506de06c448882eb089e06141d78309038e157c10b83350a4603dc0e1403980f601b403b80470d921d7c59f8039005236446c782530f4a2f0c24989e5078e02444e9898f1672024c4c789d30d6a1b84550874115721c2c57487a70b2e2d0c53f81b101e9024e22181d7144101ee03b80470d920f1c3af8b3f1b22363c1298bc300f6124c04986b50886288437b86e50122244a049c75f167e01dc06c80bc81231394084407b8696043c07040778dde011c49686c880db2d2c3778047125a1b22012cb4b04d60e140338485001a0092034c0fd0ff20d72023c039008e05f45a189e5005e000c4c7809d00720d2c4e980e100d2274c01c80e1131e363c6c8875f167e22d43d28ae915de10f4451898880d3017453182dd00f201a40df823300ee1b1c430404780da03844c7802f169609ac010834b070a1b1c02389d700e228f4059406d968a0034033cb4b04d60bcc0a3405d8f8e04444c240398ebe2cfc017808d01de2d2c4e9806d023605ec08a812f169200e44f481131686235c05083fd15de02544c7805d047100e60618b4905e601b4097811502f6046c0468b4b13a6019c014834b0ebe2cfc6c88d8f04a609645e186c902e2124c1e387b100721ad40678447177203ec3728a1d16862b3c5748aef078218340c58a3301e22a8c2138ab9030610da01cc0df096e12d432a803880db2d240468b4b0a62274c077834b177e0bcc25b806d0042027408980910126293c02e406d80ce00a40468b4b00da06fc25b82f30d92037c25a86550072025c04680d9002500e6298816d0fc600e429a406d811a05e403680d9169208e404b801280db05e45a482f3040600bc0618b4905e61ad44cc817900ce03bc1a5875f167e22cc6c78bc3015e05b439f80970c76151c05f806d0d92124c00280cf00f619dc5dc8bd7088e0e5406d80fb14fe04c45b540af969200540bc823880cf02345a5806716920bcc3af8b3f111206fc0bd834b01de049c5a18a81074a220c1c880a115321ad40d0888704b22ba4577809506ea0f7439587210a2a146c05983ad041a111a04ac785015e1e544fa8a4080cf02345a5802906961d7c59f80ef024e2d0c001888311120e440d088871b1e08cc04d84bd0b321c84000899704da259406681ed0b662ba403382f31691019e04a802f0696045c6c7821b12e21d7c59f82591b22025404886c901be2ae407a84370306019a08bc75102d9030e014808d169629dc3af8b3f156203bc1a58bc31b1e250c57980d9021e274c5a187bd096a2a84552892106de266c4cb83af08ea2264066850d0185043e5a588891106049c4058709168504261db814081f7084c10c85ba81b7086c11185ba81b32d2c136825f0956034e0018b42819f195451040cd842e08840f640bd910e068405340b993be2d2a059cd911b1e094c12c8bbf17861b2418f87c70aca02743e384e70166153c06d82fd16a902d631f8aba8143000c05040af9b22363c532863c815b234c0018594814f0d2c07d40a1874a165204dcb4b0006026a014c0e1069600a40f28b4905e60dd41a08269021d026e2cc805908f100a604d872f16960284070834b0c4a18ac0f280a703ca25ec5a1836f0051029e05381e506de00a2053cb430006029c3978b4b00061ccc070861f0c562efc5e188d314622d244c386dd13122aea053c3870e661cbc5a5898f01c20d2c30f862b177e2f0c13689870b322d2436e814d15762612050c72f1696274a04dcb4501362f145a28d911b1e026c312862b0e521c7c12982590a9a197c5aa409b8c622d1404d8d8f0c4a10fc10e84490c561ca438f8d9104a611445a486e510d1026e1e78b48810f00943fa8b40809f03f43fc87da804b00945a2898f01c209ac1a58b41070e11640f181e703be2cfc09581471691009604d808d168a2d043048375131e0384135834b169201243778025010e275c4ea89d118222e0c0dc8971009e2d243778b4106ea211c4c789c70a1e15d443286b315be0cc43e381f2809f2cfc0ca8b37039a09bc392871b009e163430e88730f8a0544396404f967e01145a488470d7a152c09688730e2a0f343a1883b0be608742a780d30732013a043c08d168a263c3048b4116921bbc1ba80e1108e0d2c54889850142221c2ba848b014e021c0d387431039029e5a486ef168224b40ba40a190062d02012c9d315e6009404fc8d30f05026e0468b45168219bc2dc89c71005) (q (ReplayFast.packedGroup 6 0x13c3ef898f010e02cc0188003071600b41a583fd00b216544c286b50dba016c2498357023202bc55d8175167e19541e38091023a2a8c5a089711572111c32f8ac90dee032a018cb4900922d02013c09b1681003e4018b4080132d24004826d07161b7c5a04009805e36dc004804f106233d420880e50f12263c5488cdf013227bc1268a470486058c7878b491cfe01f40438ee50cfe0d2c5a08d7d02160124401800f0e3a00fc00183fd0d6a0be42ca88ed0dba22144f68efb00e63d7c66f8b491ace07c413f80e1015d003e02c804880132d04004838b00922d22004c07901720224004890f006a00c2004c0b900120224443802f00f22d244c78063069602e453d8041001e039c30e8109013a009a004cb43012602244438b49131e018c1a58a5d017229045258b4300120a4c07787bb14860ff4057811d128e04f2013c2e90575003e0c9802f1692263c031834b0206003c28b80ed0a3a03a436b86bb0756097c180400f820601e45a48a7b001e15cc31f8abb131e1eec1a58a5d017229045258026801f02e4022898f14ba29045238a430f76040c0078089110e01e45a48a4b00c6047402e8ab900ae1b84551804b0c02033a02ec19d110e0d2c4a38b57126e058407880d3168206f42d181750a1203fc35d80ce808b01740358594801f022401780791692263c031834b013e066c05e87bb00820114329800f0112263c031809f017a01e4018400f905a05d4077800e81cf20b40ba8473013a0aea044c803168101e605c810f011201e42ca40898dba0224073410f969202e4049800305260ab41ab407996860b9c05c8b41085a0dbc03c40e7817200bc5a4834b06ae1ad41498b4301b20b0a018c98f0172040c36e8b9d121e00c435a8b4301ce04264438b49092605d451080cf0c7e2a8c4b88b4103620702081c98f00c60102025c98f00c60d2c156802f0082097c180404186fe2d04081804106962d144c78063010e1eec07f804b169103fe04b80e90241012e02080e101fe048c1f8804b0d55040e0468b45044903ee379824e81b309ac06c40cf9562033a040c98b010103de00184bc819b000c06640dd805e037207ac00316e900fe017803e81e300bc4f440e7805e1eaa06fc02f1b6e039414d87811af5036e6f084ef046e0a0c00e881a80db01b45a54007800e2d2a056c0ad1695019e0058066814302845a540cd82de2d2a001c003169501ce0398b4a807700ec5a540bf82762d2a030c061169502f62158b4a8157002c1c24017802e2d2a054c00b172502964b98b4a81132bcc5a540878fa62d2a041c393169501fe4918b4a80f7002c2f540798e022d2a038c821169501ae5838b4a80d32a045a54063845e2d2a02ecae91695016e5778b4a80af2c345a5405591aa2d2a029c8d71695013e4e98b4a806b29dc5a5401995062d2a007c70712cd002e5a4800b005e0334404826b001a03841a5808d0d8e15d4377800f0caa00d41ab804f0aea00bc36380cd001609ac0068809001e00d41ab8bc10caa03841a58561079e014c00c8083079e19242ba80e10696023413589711526197c044814d0b56229c05987a3030202a443840199546266c4c78019114e173c0c98b1b04e6016c23740538caa09ac006834b0c362a8425a899b01120924453404f968a263c25a814d168201c41ba844700ee05d200cc019003a0e3a01aca77010e16b430d8088801f0334404826b001a003c043822b006a04ac3d98b40801f15d400580e10696274c3638357001e2d041ba805d00ee2aea007c0e1005e0d2c4cd898f168a1584226838f0296003c02d8056808705440a98aba8057038418f856107fd00365a080bd1005002e027822b0016025c5a0802b0bf5002e027822b005e0d2c13586c7057a064c248800d005e1b1c135834b057a0674005804f00c62d0c4cc89230086013c01786c704d60d2c15e819302f6061c5a04043922a06fc2d88b41036627144ad400d9682274c02a807f005e17bc52486c7069609ac0388853009e082c34c869f0085002e0278063168600bc1a586c71682200c006888300a624540bd83c1014a08ac0054053805e0d2c5a0804f001a018c5a186c700a605ec1e080a50456002a029cb4110060a7c000805309220bcc5a4405393a6015403f802f06962d04135880300c62d0c4418215009e0a7c00088530d8e01c410586990d3e010e1a58b49016e0bcc021404f80aa274c03f834b04d62d1452780e1019a2d144c78a6300f20b740df802f1682200c4b2897111be013c34f86990d8e01c4502805280c72d041a5880300c6049c070406393a6015403f80628087010c2fd406386de0d2c13586f501ce036c5a28a6311be263c03c804f00d21fcc5a4869f103a06fc0d8878e80ab2d04401888700aa274c03d8b43011a03c202ac05513962ed45a280e71685015607a802f16821fe4363834b04d60234070860900e22d1400680630d6a2a0c0358b490ce60bcc05588810206159c1e786ef061a01540c74063805e2d040468609168a1b1c3fc834b04d6038403889d3169215d41ab830900c6299451a83a113361aac02086ef016d018e0178b41019a200c44389d30ff20aac046800311a626dc5748b4905e618245a2800d0d8e0d2c13580e100e224ec06f8947077e1c2c0b28aa11242266c14082eb0bf6018c2b3809704e20e845dd80be81eb) (ReplayFast.packedGroup 6 0x196476782c5088a055c73f8d7d005e0bdc0428b4300fe2d24301801b1ebe001c6fb8f0f0046013c0148143004a0bec1ca80990a86241c5a28257141a08ec0c68030802300bc1a58007107e0d5c04b857716820102007c005168601fc5a486030332013c001806700b21b7435a85ce801b2d0c03f8199009e000c03b802d1692019c35a800c800300045a0400d8c061b742e74001800a013c5a180890332000404880a116921ad436e86030b9d00060008269002500061ba80e1001e00145a1804f011206640018015001a2d0c027808900220f8c00281e7000225c45a48603034e1aec1ca4015814e09b400b806716921b7430185ce801f20742848b6a800300141d88b490002066400f801b009e2d0c3018495001e1b744c9809e801b2d14002804f1686000c00c800d002e1daa006c00d168a005400cc673169100565a280a70026077c1fd814f103900360028b43009e2d140488b490d6a19cc3b54009920e01ba002c005169227945a0400596820dd4070804f06962d0c0018009001a00140708375001200342848014800b001c03f898f0e920cec24781e3103a09b406c80170762000402b8b490032026c50686dd000a009c4c4805f0ce60c24022802b07060f2c324864f02aa1804581844301aa112a00ac0e10aae080c01c8015007900361a5826703be0d02004c00716920bcc01980a703c600fc017800701c200cc0ac8d6701be00845a1804f011237dc4c788031b6e00a46e58f0f0012026c01d8a4f1146259467a8d7d1cfe236c44e813916d200dc379891d018a08fc03a4009805e001c070803302b2359c06f80211686013c0448b491bee0dd43c48db70006337c4c482b7123a0324592801d000e37dc070803301be00bc0ac8d6719be0adc48e8b25131200844c78b43009e0224401800d023a029c5a48db70dba002436e80070066029c0f180211686013c0068b49131e03841a5800300861ad437086bb00c626c44d6817b012e015451f8a4b13e22eec2ed808101e5002601b803500b6013c0a28d67000e37dc4c78b4301123d7c0178db70052372c00486e0806b00d402d804f028a359c0038df7131e2d0c0448f5f005e36dc0148dcb001100d64b2862100d2006455d8a0d0069007602b807900aa014c35a806904aa33d40b5857f008e017c015801d078a180405b80c10ba5011e070898908ca3c3c7af802f00523a4c5b68d7d053a07fc57e820505f602644838257009a07ea01fc4b70071002655c8d7d0a6e00fc04e86570011010e07089890612001c01980a71686013c0448b49008a055c18f815302aa010c1db83c50c020f9c05b86490c9e035c0828b54808b03844c48309169219cc02f82f30696111404b881d07060f2c2b0844a80672d0c027808916920bcc4c780e10696000c13682690646036400b807b00d2006436e803304d2142411c4033813628340028989005600cc1c1805f0ce60c2400e83b7078a180401383610896206c1f386490c9e041c14680d7107a1112002c6dd0042036400c8069009e2d0c001801704da00bc0448b49000e37dc4c78f5f01c21e246db834b0052372c002800b00e5001604d8a0d1ace337c3088cf50f3a0adc032816b0402031426f80e5006e00245178de101b60a140028b9680133a4c5b68f0f03fe2bf410282fb0132241c00480a5110a020a013c0e10696010c04a811e80430384027834b1686000c013863f000e2d040f28375008a029c5b580d9002e09b41f983b100f60084043828d01260342022c00707c500e639f801302d9009e33e8b408043013c5a180030072005c5264007800e2d02004c047026a0112003c00716860174001802700c5001e003805d00922d22003c00700422d2400480fd016a20043ff867d00a2098c130890b0116030c31f83b1063e02341488444811b0a1c14485cc80a302345a481b100120df423b8007004215cc3fc80fd000e178c0a980510259023637e8b4880432d2400386690362008437e80c70d6a0232010c021003a0edc0bb40a5846a0a5c12b40098016002200cc00b003101a60058068804f002c013402d801600b2036c00b00d9028600580ac813f002c05040038016000a04ec00b01f22d2a03ac00b00e9026e005814d16950266005827680df002c037403b801600ea049c00b017d024600580f4811b002c21240178016005a045c00b0e8902260058708810f002c05240838016020a03fc00b12f501ee005859480f3002c3d34077801601fa038c00b10fa2d2a035c00b00e1019e005859480c7002c255405b8016016a02ac00b00a90176005838a80a7002c029404f8016013a02cc00b0b31015e2ca800b8152002c5a4403f805e36dc01f40079692002c004800700922d02025c25b0409011677281d10265009610889dd02bd002e046826b01561214005822b16820bcc2fd400b80162d04135806703c6029a005c0451682002c012404584d62d045a280ab090615d403d860910121bbc04587250e36152c19082f310e5010640e80a6807f359c59f82b7098a03ea01ac37500ed00c66db82ff08e60622016c997005a0332013c0690032009a016c11b022a03da013c8650011003e5518b1f0dc22ca2004cb4100122d244f2400980122d2401680311492013c3ef800307160ff42ca805b001e009c4c7811d03522f32018c049168100b600480e31692))) (q (ReplayFast.packedGroup 4 0x64070802f1b6e00a46fb8b411afa0dbc00d835f047e07346b3809c803300645a0401b801e0034058822d19be33d43f08070803300040fa8b44802f00041b7806d06bd003e000800701de2d041b7835f03be078c0078b48802b00041a581270f99004e5a08001000e0d2c08680e0802300045a0825f00222d2436f40118002001c01780a304be0d2c2a382c7002203ac1af81e316810046000825f005e028c1a58547058e0b3c16880e10002001c0178bd5009e0d2c05180dd001a097c047819f02da0ecc00980010766013c01786d90146003412f834b0a061fc424e84dd00222e92009c01313c213d424681c511d213642178a4480270004017825f0ee61b64051834b093a13741aa8ba502220712008c7e1115100365a4898f168a00343398b40801f000435680ba801b263c5a2800d00022d2437e83cf119d003600080f1168a266c184800d139e2d02006c17507862672004cf5f0131001612d804b15f60bec12b8008800300145a1807f0332001c0278b490c06003c13680110dba01e435a8b41034e029c00082a3039208641ca40018002001c6fb802f000a24946e580e1001e09b406f8bd3164a36dc12282f1001a2d0c027807f1692015400886dd00f2026c66f8b4102b2359c0328a170afe0d2c1ba833f00d21ad436a86cf0332) (q (ReplayFast.packedGroup 2 0x1c00880e1002a2d241e98f711cfe01f4078825f01be003c787804f1d9e00bc6db80291bee2d046be836f002e006c1af8f5f13de07345928d6705f213dc0a1809d004a0bec0fa80091d26241c3b28101014a001401d8a5d08320a74755891900d6000c00f800b00c1007e3c8899f153d0076000800d000e) (ReplayFast.packedGroup 0 0x2007400c8013001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082010000000400000000000000000200080200008200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082010000000400000000000000000200080200008200000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082010000000400000000000000000200080200008200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 59, 77, 87, 101, 174, 204, 213, 219, 230, 235, 250] 0x4000840082010000000400000000000000000200080200008200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
