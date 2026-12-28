import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb956b236)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1662ac51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635469893)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e478881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b806)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x102145) (leaf 0x110a1f)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17a2744681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x17a2c45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10d1fb)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da374688cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x202384688a1)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f23c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be35c69897)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19e31c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10615f) (leaf 0xb8569236)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xee19c23827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20238440861)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5602c)) (.fork (leaf 0x15a2944682d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1a433847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63ac5d8ab)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb9d6c236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc2d7e23c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6284d)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10e1c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x105147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11a804)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f478881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c456831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc357f2fc)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c437869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a236)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5702e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10f1e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2dc59897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11de33f87990ed9117e1f48451898e1282226c9b913822bba20cc961083110ee4ce899915dd10d61d58391083b0d1c1a4823088370fc449a841992ca095220bca0b0e150b5616a82308117022c3b2440b898e13243c743ff8232046c11d43fd950612a21fdc901120608e21f9c3c712c2256a1f8cae11262078449a43d389761d921e8c345068608c21e7cf811f210bae1758dce879b0bac6e643cb85d6372a1dbc2eb1b910e361758dc685130a24673438b851233921bfc28919c50dce1448ce086e30a2466f4291852233621b5c29119ad0d6e1488cd486730a44669433785223342153c2a719750cbe1538cb886530a9c65b4325854e32d2191c2a719650c660058caa862f0aec62a43158576314a189c2bb18a10c3e15d8c4e861b0a5461942ad855a308a184c2ad18410ace1598c14857f0acc609428f980a0afc1478bf685f70afc5f942f58e222ddc38742f18e2a19fc37642ef8ca6195457742ed821e2b6a175cdc300023712163ccbd0d0e32fa162c7970f321e6c3ce825511f623f457742c393060ec41ca42bd8112021215bc6ed16da1baa154cc2b0b2e30b2153ccaf04c232c2148cccd199e1a52146ccbd165632fa145cce919d61ae2144ccdb04ea337207ccc9b19322c9463740f5990603d4642400b801632546418c85050e002c15c82bb192a03e46228c5518ce002c15d8295192a03e464b8c7b18fa31bc6318c530586310a143cc591642316a07ccc85190630ec5898c3c80170b1407c82bb18ae0ae462482b718720ab4614828b05120a3414882a7050e002c7c78f8d1771002e0058bc6850f0a1c5ea42a7854e2f7a148c29117d90a361468bfc85130a24606428b8552306a07cc2bb05720a5415682b318d631b462c8c5b18aa31146238c3b187a30d46118c1501f20a3c1458bf517ee2fc45f280f717c503e66028bff180203e415e42c585760ae414a8c7f190231bc1608c6718aa311c161cc3318562c3c61642c198de316458d8c5a857f0afc5f0825b17c50afe1458be4857b18bc56d42bb989609a462642b9852a0adc61b429585720aec14a828f0516301c6048c0117ea2fdc5f88be501de2f8a15dc2b3182d0ae61568c24856f0adc15982a918310ade1568c268567303c0018c10855b307412f8c1e85530a2414a8c0a85130a341448bfa851b0a441468bea85230a9c1488bdc854f0a9c1548f8d1f162eda154c00b17890a9e1438bd2852b0a241478bf885130a341448be8851b0a441468bda85230a4414a8f8b1f122ed214ac00b17850a461438bd0851f0a241458be685130a341448bd8851b0a341478f891f0e2eca147c00b17810a361438bce85170a245eb828b051a3e147c18bae851b002c5de428b850e2f2a144c28905163e1c7c28bb08517002c5df4289979a0a1e56b8bc880172b4c5dd400980122dac005428580122da4005428380122d9c005428180122d94005427f80122d74005400780122d140054005800a2bfc0034275800a2bf40034269800a2bec0034003800a2be4003400180022bdc001426180022bd4001425f80022bcc001425b80022bc4001425595b22b54575423b95ae2b4c574423995aa2b64573423195a62b5c572422b80162b3c004422780162b24004422580162b1c004422380162b14004421b80162b040044217957a002a10acaab0015084e548800a84232a3400541fd94e6002a0fbca71001507be537800a83d729b400541e993aa002a0f2c863000d0786430800683bf217c00341dd90ba001a0edc85b000d076642c800683af20b400141d59052000a0e9c827000507464128002839f208c00141c99042000a0e3c81f0015070e40d800a83831aac00341bf8d52001a0dec6a7000d06ee3528006836b1a8c00341b38d42001a0d8c69f000d06be34e8006835b19bc00141a78cd6000a0d2c6690005068e33380028343170c003419d8b82001a0cdc5bf000d065e2de8006832b16ec00341818b72001a0bbc5b7000d05ae2da800682d316cc00341678b62001a0b2c57f0005058e2be800282c315ec001415f8af2000a0a6c575000505262b98002827f15bc003413d8ada001a09dc56b000d04e62b48006826f159c003412d8aca001a093c563000d04962b08006822f157c00341078aba001a082c523000503fe290800281f7147c00140f78a3a000a077c51b000503b600385190009039e00385170009036e0038515000902c60038513000902be0038511000902b6003850f000902ae001850d000102a6001850b0001029e00185090001029600185070001028e00185050001028600185030001027e00485010015025627c8008812713d4004409189e60022041c4d100110206267800880ff1244004407d891e002203cc3d3001101de1e8800880eb0b1c002407385820012038c2bf000901be148800080db0a34000406b85160002033c2830011018e13f800880af05a4002405382c20012028c13b0001013e0578004809702b400240378156001201ac0a9000900ce0418000806301fc000402f80f20012016c077000900ae03a8004805300dc0004027806a0002012c0330001008e0178000804300b4000401f8056000200ec0290001006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20dc49b40fd907e095204ac11315b500be010803d007e00ec01580410006008c00e801f04b629443f7802f0d6e14ea017c09515c60d9410a802e812b140457187ef0a062b6c08a8a510a1a02542df8a5102be14344e580fd0cf608e204acae314a21874285861f1026025428489cb029216d40b486570a8608e40b181650f261e3c20589590d2a2a1454383bd10ae099c4368ae314a2229c458851d050a1adc28c83e907de28ea28cc423083e01f428c414994a2122c43688a681fb052407e45bf82be15944e588310b76059c12a4519885a2bb2285c5650a12272c285450195c6294428189cb0a320d9440785530b7e0f042808167091621b445345bf8b1e21b425d451792722b82285c8310a2e16ea0eac3d90a15073e0e781d5114916f64ad8b8312b116ee42981cf12b114260af85090c3916e641881cf04aa168c4a845b78d261e222dac19b032a187221ec43d15d916ce28e88a68b632b6c13881148b5b059c0c0863c8b333cec1408f3c8b0f059c0c086428a372cf4120451995b609b408a451782d20952289c26b0a3d143e1ef84aa89b32b6c267c27b0229106e08a8ada841f0954016c83f12710086010803d003e0104016803f0006008c12d8a510fde0692106c80f10260bb2087cadb1622043a0d2c5130b2a163c570850f00ff0e4c5ab838e804329443f7801f003a008c010803b008200ac01f803d005a13642d785130aca133c10788130006096c30f850d15c601fc43585d3041a1adc5348a3b034e145a03fc50d0a26187430f8565071e14641a58ae1034a146c41f8847108a058c3c9878f0d222a1c542825508360f6432c865709721a1c53f840108061474577807f08661c6c5318a748aff1adc51d45279cae39b228bc1d10471083630f85d3102618742b2820d0d261a4411c8509039e0724293420d8a1a187c2e983df034a2b8425b861d10d6229c46f85230f261e2c1068a890951083e588820f15b6145c120457d9d9209fc76544779eb611da267c01f003a008c010803b008200ac01f803d005a1364289800304b6156456d85af1622133c1c7839316ae2b8428987e70c3e17444068a51034b143428d84d304721a4c0d287928af72b6c138810e8af32d64254457587be128a28cc33d071d0a0e1418f6488ef0a0c7b1436386c62b82016c02d139e294423b802d020216b401e8041101e15d428c86b70a751466020803d005a16b4080847704b6000c01f85188a1712dc25541d783ae142a287c5890a1d146628c85650fde14342c4858f0cf6095441882388a3317e4303851916e618fa2bbc20d0aed15a63f385688aef1e643c945758bee181431e45698d8214ee37481bb0dcd057e0cb815e8a3317e4303863c82bf057c12a450193a2154c2ae44f98b8e160223bc47709c62b8a23bc02d00760104011801f15c60d9628187ef0a2900b601e803f0082008c00f800304b62b8c016821509c600be35b8a510a061fbc26686e9037629a4017421595c6137c5718a510a061fbc28685890b1e19ec33f8255047220c42b2415f8a02079445140fd8b06057c12a885112b100be4368565114e28ec24581a703a2160c11c402d95c62b6c07e85af007a00fc020803b0042008c00f800304b6272c10a8041007e007c011803b15c600f426f8503004229442b289cb005e00b4001825b07d229a423b856513961f9c359861f0c3a143437485d1037614241b288530cf608e223bc23f0fde083430f861d0a1a11dc33d86870d0a14242b4857510a2214c12a85230472196432b876902ca12e44ab8a89150e2a14255833d15c2211c53f84030a322bba10aca5110da1adc5348a3b147213e435b886d14a2140c2b2855f114e074447088df0a7608fc3f7820d0c3e187428686e908ee148c0d387170a121da411c821502ca255c5438a8515dd15d64ac816506cb25640e7867b04710d8e1b18b4906c914060cb85008ae729a451c456f8e2a19d437745198a3a14622b6c7170e362bba2b4c2810ad115ae78484331e1515a622b842b08de12522b3c8db16ee23622b2c8a51742228a2b1c97115dd0a0e7af82831ec115865ad83968abb157456d455f91c6295c453455d8c6e2e1431c455b90a608e22acc7e70b96187a2aac5d30c3d150e0d281a30f2514ee3f384f30c3e069c2e882388a4f26fc4ac451f840608fa281c9a10a051466219851e89b3144c28c87e709b1148e0cd81bd04a914863838b8f0e11146e30e850d033606f4245851a8a3f1c6c53a451d91c2238c577451b84aa20fc451451984860bb428bc7fb0a2b187c5c2861c8a2726dc4d083928a23067412a450f8a1a19ec33f823904aa21cc41888a48a1b1b9c5c786e48a17069c11c4509833a122c12a81e11145141e42988d08a0b10145a484068a0726bc4db8ae1067a0e42280c1e104a913fe4698ba111a1133e3f384ce89fb106c57044f989ce13b427bca510d6e29a427ac86d147113ce3f386c1099913be2528ae289b3133c17683930b9626dc30f44d390d2134641b88a4899f26842ec861e899b14e452886e689930b44165823089770954245885111b1023e047859915c1125e200840900ae10bc11d42d585b60b520eec95103ba255a249c15d083d12463978735083109261248b410485123e3d6848a891b1fa43f88aee8917239446f8254890b13841048191047d120629b88e51151) (ReplayFast.packedGroup 6 0xce637c8e0285d70bac19c87751b650ce63848dc0864b0f3419287751b610c963848dbe861f0f2c18787751b5d0c3e3848dbc86130edc18487751b590c263848dba85f70bec1bf80bb198a0d6a17dc28b19e10afe15f837306720c9466142bf851633ba154c30f0d460aa418482bf05f61c4a345c7970f361e743cc82550d161a5a410c48b04aa22ac0ec88d68ccf0c542f482390a9e199a2dcc1c90b710506130818702ae05023d4c17f061917061d387a889eb294427a43c790420f1c2e0482192fe0e521eec26107ba051c0a046998e321a62042c25f01660274042450f95c612dc287481f84b6199a0a5c43102950a4e000829b07b60a4a40ec27f12f2275a40dc261030a05640a044f984be13e22bbc2030aed117e22f8ae29033090459b824489531db45be876a894b2b8c2548b5b094912ae57184ab16821292087c10f012916b62d68ada902f12a457144a189422b8a409c4ab15c50d7e1af8ae0901b000441747e5850229d23efc00510cd13c614284f08b8b09a42e247d9926e2b823eac93315c11f4e00082928f9f24d45704571800615c23e6c27f13ad1ed6130814086c30d84570436786ce2b821eac27f07a91abe13a86ae8e97097c042467384b600e2164c005059105b613a816c892b0a0424a407b800601ea320c2610ce518f61428ab48013002455f410d821a2b6a085c10b15b5128e2518ae28c7718f456d458184be160231cc64115b518de31b8ada89f718e456d43298c762b6a189c00909f50ace35b8a510dd50a1e130874b0d2619ca05dc3290176328c07c8c99193632943268adb190a322463982b318b2034c62d40bb8f6a0c4c6428c83050e0c4c64187b501760acc63a8c5d061e1a8c1548309057e1c4c17d8bef16062fc2143cc6f18e60a1c15940bb98b202ec62d47c784da092a3e2ce8500463a1a16fc2df05ca08c23e1c0cf019608c23e0c7e30b2a188a1d8c3b113360e4a3ddcd1f0e3a34821f1c3e3046104460888ada8a4b096c43785510a491c4e3898c0286270c4c64644b989723d523dcc4b91ea51ed61898c8e85530aa461746a38d4630fa3d8cae1108a26c449847af8b261eb63cd87688f57120c2398aec8f532b841d8884512710cc671983311c691e9e6b6879f1add1e563cc867f0ed91df63cc876d035e1e423bdce8512ce3a1a395c80b0a8e1c420fdc72b03f609543bcc00504751dd66d482791b4d1dce6bd8d6d168635ba3acce3311ce38d23a8c38f16320e6239ec15d084d1ce62c989b10e6f122c34b82548e5f0344271824a8e5b0e545a7838e8e4f258c4af8aee8e4b2414228c45115c51b4e14f842f080918ae15185ef896e10021e1c87b063314c445243158d7a1b0c11c427984f2205c56d430d84a20902160c20b041208c215dc3c107862b6c2d58636857304b409e88a2854f1b443698238852b096c29242918d9a1b1c11c428d90da292445642898eda2e2c3b440f58cfa1d92079c909120e08e2005c28d0e4a0a2414882ad19960a9c18a830d00160a5415c82bb195632646568c59058203cc62d8c9b0bde30b2079cc33188e03d462d8c591936326461d8c3d01e618ac56d40f598aa310c6298c6918f603d4648430d861a318c18c80f918ed0c5618c80f9062a31ec649800b19591c961458cf4851b3424683872519ee0a32392c2ad198e0dac1c5832f851633ca156c32f0e4a0c4c64982ad062a31f2392cca9062632346418c85194e326c5938c9886270ab463c8c7705820ace1478c5e855b0a3c1868c64851f0c4c3928727055a0acc389828e8e4f0aa461847258d463102389cbff0aae3002384cdb5000e36da37dcdef000a37c237ccdfd10e237fa356c6ad15b63aec1e38ebc8d5b3aec4e78ebc8d573c9c5298f2889732b8c7a884b91e9d1aa67b882851ee50c5e7bc80091ef50c561868c69062e1a8c15c8c44861b0c5435482a906191aa63518c428d4f378442b8de28d4b1a143b246a3987616bc61e46a19932326c34fc6610cb6095234ec879134214bc452469b8a7226842b246998a661bba34bc83f11591a3645388ad0a6e076412a468b935a269c5774689897212aa33cc79b0f32122a336c00105a619b2338c8d111b61524334825511d62bba334c8e90cd119be52f8a45147519b614d82928cd728f45d28a3688733c2421c8f0a8cd323bc12a46678b9214b4292465d90da292451d4655827e09540dd81bf0ecd18fe385862f027e095231acadb02ee067431c46338c5a1ebc28e4631925e2b82317c70703621c2a316c7b10f6a122a30dc80f0d261c1a30cca37172228fa253c4a715c5182e40586368c0f27644ed82388c0b191c12a460181a20f041c945f981a2139c1c945f783fe0644273826d047d17a643f88850471171e05c8ada8b8710bc218823a817b02f406082308b83273c56d45bf95c224d45ce89368b6b2b6c31d81690c6d150e4988ae08a3312dc1ef84ac8a0b25ec4be82548297052c282450b8862052c202449984e206960b882488083126c24c823e807f10a45978422807b198c3328aee80771ce439a8aee803f007c2718ae2805f21cc11c402b8e1e2dcc386402392ea25bc12a40218f522bba00fc03d007e00ec01580410006008c00e801f04b60084017809515c629443f783650349140643a88a4842b122c453415f9a4a34ea0a4c59f0f1d04565ba86408227))) (q (q (ReplayFast.packedGroup 6 0x9524e8c9d115c626ca4e8c4a3097e083c4e7c4a11512114432949b384062b844d98653041e10645be87d9107e09544dec79b0b461e3a48fcadb1392247a4dcc41904aa21444ad49b395122e0c344892f041d268e4e589310ca6168c12a885107e5247e56d85ab0aa618da312c535114e247c09e8b790c4925fe42088f9115125c62c485808fd703141d383948a570b8c16e87eb16a203141ca82e305ba0b8457182c1077225c4250845114a22a2457083b912fe16a435b8a3914ce252441b852b0f2225f23f5cae1135e2b8c16084a3097e16543e787eb15c60b042508a8908a2194a3f5c20f0a6a187c31287f70fea1fac323813b022e04f456d88a701a2290c12088190e4e299c367870a931708fc59a8244931314dc45386fd827e1ba2164c2c9047514ae34986fd0a5608e24bfc78f14a21adc51c8a6712fb02c41428537058a229a295c52b052925ee2a3812d027604f438588a714c2299c4bcca4d05dd25c625184bf09422a24107894788a2194e34887990f2100b625184bf077203145708adb005a206412c8a5112ee083c29b88a7024e04f44bc402d95b60ee42508a890d6e00b42a38947139a26f45c08639025a04ec329813d0e16229c5308a4d08a225c4577494795b6151c2d58636805b2b6c25184bf07721284544894717021144016494795b62b842508a8908a2251a4bcc63917020ca24bbc67f0f3212a24b8c79d0f1d25a652488451293229409c88ac841f2b8427e84190b26083a016cae10f121e3c348879b04aa106401649478b5624c24a2c5350c8e18924a0c41904aa20fc3ec493f83ba1e3c3cc8254927b2b6c32285a10c7524e657088451502150a49bc53914b6229249ac5a70b0111c62388454926726bc29c82bb8b2a1fbc30f40fd95c20f0456d89cb15c6080c2d582bb0c76045c4988a890d1203f42bb869081fb2b8420c80fc9263255c498878e8b5b093c132824881fb13f428b85ad01f924c63cc8418925f1a442bb44bf950612fc570491f827a04e431041958eca06543b547b195c22a043d840bf817e030c118491b847223f414a47a594ca00221f1c20307c51e8624587a50f41244e2cf86450c85241e297829491fb1b24362823882f705ec11848fb94c61c6c38548f391a223540ed863e91e31afc35d823891df14c414a43ef87de2b8a469c6cb14d228d2467c6830ecd232e41c880c918b1f8436087dc83432b842c9876903421f3a45cc4b715c50f8e06288b887c30f841f148c385321f4a460c043018605cc33941d583aa2b8a45fc29d0fa5055e0ab87b4917b0fb41f58230917712dc25648b984d609440b8824a916f01140c78672916317742c043b9877226c457048a385ce0ba411847a18a3a1e84245489d90a62032417cae11336150a413ce611cf520967308e74904738e472747759c1e388a384ce0f1c511be638486f88e2735cc6c346fb9ae63632355cd491ab91aa66a48d62866f0cdc69d41fb83f6345a353ccfd1a2d1a8e0fd8d108d2f33f4688438d86721dd471d433986121bec71243098d2e0c2419c838d1bb11a5e3538e1086131a5c18488271b3d1a5e34b88251b111a5e2cc88231ae916661b887131abd0dc61b886ab1a950dc619b86a91a790cde15e83711a4d0af60fd83371a250a2e12f801307a20af20fdc323051633fa01cc00f001a096c03084c9007107ce39181f303f50a163f88285135a297453f8ab4851f0a3c41742bf851e322415f86a319410c8e14783230d2e322a25cc599097120a641484b890571664415489b905220aa44ccf071e31225e7828f18912b3c1c78b48939e0a3c5a448cee31de9223e7718ef2911b3aa41e5488b9d063a62433ce811d3121967418e9690c73a0474b48619cae39ba42fce2f1c8921767188e4490b738c4723485986fe386a175cd9305d521566ca82ea909b35ac6bf484b9ad235fa424cd6b1b0120ee6a18d548017002c6994831801634c2417cc8906450a3e417828f18c120be62e8c74862f3da418b438b9ece0c5a1b5cf691ed90cbe7b38f6c817702ec68d42fb81763462005c0bb00163472156c2fb1a0102ee417832f07160dac05d82ad199120be17d8d04905b0bec68143179ed60c5a141cf5d050512e67a684b890573d2c25c47b99e8e1ee22cccf250b3120a67918598879b3c841e646ad9e3e0f321e5ceb907950ede75b83b68afb3ad42be86ad1d8515f62be8ed08eeb388437dc6a71c190dfe6ef837e86e737741b9435b9bb60d6a37ccdd706711a9e1c686f90df637543538de48df71bec6f946f98df23802175cda505d50c966d18324861f368418747099b3a0c221c6c827071a1c246cd87751b551c263848db8904f3614412cd711047356c389cd470d5734e4354cd2306e3343c19bc28b19f50c8e64f82be85171a8c1458371066e330464e832285170a2c67646a3990e1a5e62e8c7085532fc415443cf97de0aa218bc3cf062e1aa47bb4317862e3dfa1e7c3cf0d2e1aa47ba4697862e3df22ccc5991e721aac79745998b323d0a1e6c3cd1e6e1aac79643cd8b323d021e5c3cb0d5a3b1a1e5c57d1da90ede1db86ad1d890ede2be8ed286ff0dfc1db86a71bd90ede37d8dfa86ff1be4704437386e60dfc3538dea86ff1bec6fc43738df2381a1adc35b06e61a9c6f443738df637da1adc6f91c090ce619c835b0d4e379a1adc6fb1be9) (ReplayFast.packedGroup 6 0x27ac3b24a7591aa2e7c46b4a738a922352538c67b047129be1288171048524fe3cc893e8e47347c3918d2094bb3bdc2b588931e023c4c50e4a239ba20a946e94a038b8610924ffcdd1108e374a4f2c42d1445278642289fe9367095c1278aec8ceb19d4320497d8f1e23063cb88c092f320fc45681e50a2d251e12a8737107e250e5b888aa851b2114146493f84b21dac33f46cf8d9e2b6a32ec6070cb924c611c825b05811b3e138810a805b00b436780c50a560eac1d38ae111ca27f2460c79d15dd22e673e8e928fd704fc0938710810f021c3a5479f9d263a9237bc0b1015a049c31f46d387822b6a367c02d0d9e2e7c4bc46cf805a23944e845f784e2062c11f450b80ca23021dcc12d020e13ea164c0c507560e4416c82d3058107165368a02805b071425084a315120314016852b07720e9c25f820f08a2194a0e2c0c5005a14ac1dc83a715c626ca016c0c5005a071428589cb13921fac1ca8a69018a1adc56d84a1151217dc329862f04da155c16482448a1700b44f085a309422a2453481b908a2194a188c85112b6079446d42c981ca0bb2161c08f056b10644ab421784da147a0e2c02d018a206412c81c513961fac57089770bed071601684a3018a206412c8ae309422a244f085a3038a25dc4dc41c5896e2b82016cae3005a03140e289cb0fd60b0c4d941c595c6284410181c5011e10645718203127e256454488510d1209543cd87af0b2618442e241c595c2279449f8a8903a901f603e8aec8373122c12a816d90a2236a047cb830b4626e2042c3a70721020642088a8805b031401683ab072a0e4429589cb010a02b4058808f15c60b6416982c1094605b416c82d31396021400182d701022b8c16084a115121e944ab895f12c611443c4878f0f2e058438086f7147105b645c8ae0811f274435b8a690a9618fa045c6e7026e1bb2040cae30582128c25f84a1010202442d780c51032093c12b82590b562b6c13883bd047e2bb40c282310e96023c04380dd01161da420d86850d0e1e7c0dc81c508c6170c369816d047505865228a4f15dd021657182d905a60b042508a89094612dc57089e10b46251c4dc402d818a00b40428931094612fc52e852b07720e9c0b089cb071e0b8410b89430bf61f3a10bc4a115122b8435b8a511472085c228897d0f1d05860628a5d0a560e9c57083af07420ee449884a1094602045448085000600b44b482b502c225ec12082450d9e29bc25080930b5e031429583a715c20ebc1d083b9094612fc040817d02f216ac56d83c104ce0e3c57682dd04621d2c06f808f010e02542a187cf06160c44423896708ca10ac28582c894df14dc528871905670acc536cb890dd125ee12c82510a6e29444fe8949027e20dc18a86e8856b25444ab896314da1adc4bd8a6f012609b4133878915da1a5415a87ab08561092537c2451316096429b8a510e321ba24bdcadb0a8e25ec27d4a6d90320964128853714a227f409f8a1b0dd209c435c823e94bb021452e8b9f12f1297647289d094833c04789497991ca27e2498c08515c624c42d58adb12f21ac4520497991ca25e45cf89f892f323944e84931810a031452e8ae3010a0314498852b07721ac43a883c112f124c64728931173e27e252ecae10fd60e9c4e5852b11ca2742520c3c10ea1287644d86ad05061ee41978477071525e64e58a1b15b628744ab89630a8e25e451eca670011288e2158aec943b286c56d8a85150e25e42a34a1b824e04f427d497995b613ec09688a7148625e250cc251093124c647289d0810b021450c80850fd6272c4988ae3040628444f2893f1512075250cc8b9094528461018653170624ba506c8531072276440649fb8f3609524fbc695083d268e3cd85c48bef128c25f84a115122b8420c820f07722e641e387d513c2059c4dc40e98a3a297c3f2408595c6031407489cb13920e3c1ca8adb077226cc25084a309ee2a2425f820f010a194a074cae115c613dc07480c50412082c4d988a3134503a625089e11512168c4dc84c70ca5021613685f7048a228c074808493470ee41c84931818a14ac1d380c50a560ee457189b30942128c54484bf041e114432946b185c60b74160452b872a2d441c8402d926200b4472852b173e27e2295c8e513a103f635886b5047100b607e8931018a00b42958b510fd500b61c889fb074e00b207ec931018a03f43f583a713960e445a888e513a103f649880fd0a5623944fb8b9f13f103f606287510722272c1dc80fd11ca268a504cd4d1ac1280e37286eb04b21ae41244a0193a22e7c4fc49fd8a6e27ca4fdc75113960f0447289d093f3152c53488d693ef23944e849f394a2278e4538b99115127462a58a6911a9273e2c685809347152c53488d49263031449887eb074e0e444f1493195c6031457089d107720f1c1ca89a309422a244988ae313a203141dc83951346131c25049319262168c4dc89ce93cb168c245825510a2159a4f1c9e316a2272c571820313ca2a240ea49e5927e168c329848b04aa21442b349e39172128a4f0c4a11512114449f451195b616ac4ab81dd0a2218ea49fc93f13bf1e6c3c749dd89160954420828c93af164c49d41af835e12a24eac67f0ec9268e06283b9078e2b845cc820315c2268c48f49d38a6208e24d1c9a315122e0c344892f08321f544ac859310a2)) (q (ReplayFast.packedGroup 6 0x1be637c888e97ab02d40b98b0a97a7267c5704bd195b60444584841a979f3a3c5e6cb971d4215f25e5cadb00d215ea560c71915811d363a7874d047107060e082549793326c64c81230c9a2b6a3cfce7d0f3e0eda5e3c607107a20325aac12504a90cd67198b551c690cce199833515d900be43c802e978b27142a988d482db26fc0b64bc3938a267c4cb4bc18f1e2e343c64bbf8862055455649718e8616a44b84b958ba616243a18bb08ec705e40be8230826b2e543b1413193ca04c409a85c28ff714e43fd86e6977b35643d38d611aed2d6629c8b5880e7107c039842697771fbc3ca4bb98e2a1a443874bb78f320a3a5dacaff152614425d9c90b121a08e25d8c90d0b5216025d7c34305320b2c5694ac38326003416d80450179116622c8ac28ee735f43b98d591ac12e9e4538ad70fd609525d2c247162e08fa5d0c0cd0ce502f611880bd0ce51ece2a886b5087b14b414a44399e123c2c21c843c83f335b43d98d6e83eb07d40fc8aec973b2e447774b9982b62ab25aec59104a92d3623e841e962b11f421345ed8bda17ac11c4b119622159a586c10b162a04321b0cae106ce2c341b04abf900e1e2249ac05d021d200e3f185950c3d044e570899b022500d61768035021518163ac8e3c83cb22b44a481e504a9177e2ef893488e3200c55f445788ae11c2211c6450c09047e34a8422823b047408f8aec80eb01d411d4af98d0a292c373457595c612dc2ba4a638bc21afc52ec54f11dd288e4d589b515dd287653188e314e922665708af90fa90f3e1e78f0311322d7450e488d879e2972416c3cf143920a61e788288df32d34446457d969a15f2163c2c710590c264ff86f885530b1c4ff82a9061238a21adc9ff06b50dce4ff837290b327fc42c42fb858e0bea156c2c7055907ee15482c703f502ee16380ba86730b1c4ff82a90671166616382a90b310e3615482c713fe0e3472746a385520b1c3514337858e0aa419b4323858e0aa419140f9858e0aa407c4371858e0aa41b88d629077002c41d489b879e226a25cc3cf097120ae1e7882a879b0f3c1e646ad879e1ab2448ca231121223e511888e876f2d341db43cb969a3aac1e54b9794463b7a5c8ca231dc12e3e2e885d50471211e4da863c854b211c1528ae0971706140c48230971320dc2a145c98b921b3448347b78322064c11847b38f6e1ecc12a4b8788a63c6a5c0c73f0f360a225bfc32b07aa2bb25bdc7d517321f3a5bccadb017204425b9c2d305b208c25b6c5a312a92dae53486f713f12da60bc830c96cf2b841d383628c9b326c3268c9896cb31642e78c5a96c3202c3884b5d9e2a3bdc77e4b598fde1b9a196c26d016e091215ec2a9058e0af40af87ba86570cac1968aec96af26fc4cb45418a8214a414a43318662389c7058e1296a30f3c7818abd113220ac3568b4b85061ee423b8b4a96931e2c5ca878890d321a443782389063272c4df807e80170b1c4188b511a162d3c5a4800a96a30bec0054b4f83ce33da511ced707de3b621e7cf3314d10aa6154853d079d27fe4ff8a2315c12d3675789b71d592d2e7b7831696930ab405d494192822b822d2c5df0b4a16025a2c0b704e229ba58cc0b702fa2c6259ec17f166b11ec22a4b338bc615344774b2f84b21a143b24b2d818a0212595c17d1615016602c801f0ce52c9e0d886ea8913122423e8a38964b062c0c68a36943302dc50c4b2384720a442f1854d05292c8611c867d052208e43038286829b0e9c1cd40f7829a03dc11c4b1b8bbe178c11c497992f22b8251eca9d14790ace38c86b705652a364cd8a8c81bb039406e835e9633018458541e183c207644ad4b139512204a588c1e503b6256a587c239062a19ec0454b0b808619ca582c125027613ea581c0f701de18da57fc63b022e18da4efc6470a6a25145bc86208c97167c4ef46498c92192c5774afd91f2290c4564afb95c2211c2ca854295f32dec28b4af795ce2de44674af594d2154c579c29111e52bc656d86450b3e18ea575c47d08a92ba63f785390a29233e3cc88ce95cf1e64341876a95cb296c342850c95bf294c4534add853a2b4a56cca690aa6234256bc8a703be229256ac6b7158906f63b281bd0ed127563f789d495a70ac43e94ad1808e19ca09cc13d02721872567cadb0b561572256c4af09592b36328864f15dd2b2e128817f04850206245808104a92b2638a869105e9251e24589469083122c12a88411159250e4a188ac88ff11fc46a4ac7898e12b2562c7150cfe0bc45b886ee813302640434ac388ae2bb20cdc16b033613ea560c71504a905de4a8831112b605dc12a4abf8e2e1c2a55ec56b1e25059e0c0816709f52aee77e8f0e9573119c15f47678f36164c14744bd8fd21e5c25442bf897a13c2147c76717121da20a4c48b0cf2052207cc28f01f20afa55bce131c4d2ad628e853f13c5079e68f81e71a412ace09d86e8956327942044aaf91ca2802556c4231696109a37ec5370dfa27f2399c67f0e661bb2555c553139223cc554c9650b42255a553ceed1df929b653686ea954b1a4438781bf0f252a8e3488791037e1c3a54bc8e513f92a5613882428ceb0c5433a45059d0a14147434a938f1e06cc3c44a918a2e065c2a14a8f84ce09dc4f24a8d908e2522545ca1b13f9080617182dd046107fe0ff820104612a0e133824293d7) (ReplayFast.packedGroup 6 0xebc1d08aec8927131c2494b338bba178411c458b8b161602596caef0f3a29ec3b44b2b92a22ea44a94b1d939626fc1cc4991932221c41c84b09939627241c786e381a22b6a36fc6df0dc61d92580c2c1165e1ed228dc0c504a2146c1214af58f5e2bce0de825481e720dc079880c95bb0a443834ac7900e172c31d496b84f209ac3c7456392d6158a340c7150d021bb255cc8431131207e052881e947b17a43d94a1187522bb20f0c62103c1213656d89c9159d207e18a881e848f090458e8246909321344248d6d1ade35945a18d5891232cbc25b84aa8c4318840c0861e865b080c196488f95b6320c5b280f887970f2c448435b8796223a187c30f06b50bee17d8d2c93ff02ec69748919722224227ccb911de10dfe27c8e8b1d450dce1b989ff06fe3872506c3731c3115f61b98e1689f315f45cb43b79d4e0eda06ac0d509f1173e06985cf15b5179e06985e715b52816570899b106e21cc0f28112809f181c02745fb802a17ea054c0a9178d256e3a28a108bbf23fc2c685de92770b7419d8adc86ab26bc1aa46b58d6a2cca12cc25104b21a14373492d87b62b72164cb410591247643a8a0c87c7138c1f148b18e92163445848b785b622da39ec4c70e790a2e006828a81e321ec078491580be2f5246ac3eb175d208648685de8ee32dec570459b81822caa2c2c7430b0a166c2c046a7858e1a9a1a8c279100e0922088cadb0136044200ec01d09c62b8a1a6c7431761007600e8351069a172233bc27904da2d2231fc889110e08e2086cadb012a2c7408645ff94a22b5a2edc845149222922e4c9cb139226fc56d80d10729119e068852a88c7119c2318aec86eb082c571436d81921d2a06bc0d707210d562ca835486af14d44554355908a2a0449d42158cf61d92063cea5076d01962a98706806f0194339401d869a0de41ab835106aa007401b8ae309c6031c5b184a2809f08e414886930e8204da01bcae311022d0410588710722034406b8adb0bfe0b0200ec5c904d20d341bc835706a20d54027803700960dd41b6801d0bb608522ffc5ab117a2c4c3e9885712a517ee45e8ad2857711942158408842b1d143f785950f2a0aec3a287ef0b2a1e542d58adb01a20e44571820b04122dcc10a42bb95c6082c15d820904162dcc10a42bb87222cb406880d715b62f842e78915123a0aec09a852d0cf60fea10aca510a7226bc10a45f194a214e445245db96822b8a2e4c34d06ae2b8c06384e316c6128a2d8c55111e515be349813689f3035c11841e195ae09520ccc52d15f104de33e864081e315342e44027804e2b62063cae309c6129a048c58b09f1009e4298af4803b2b8c01388ff026e009c27180f10bae23fc5f189570b5600743a284a316c6129a00ec63f018e23fc5f185b1003a256c42b82c1158e1f4c0f088ff018e174c5f185b1003a0b04000823915e6256c56384ab10ae1f4c2ab8091018e0e1c58340918522066429f8b0104b2093c12b821f12f6044404889e4833317ec47f80c70ba60b0400082390d260a4429f8af317c6256c42b8957133e17642ff856f009a19dc2ed86870802294c0cc8b27174d176e34982870eca1db44968771114a2814383456f8582000414887d304720824105856f0cf61a643368a69040220820f0c387012904de5f28be312b6214c47f85db0b9a267c2e985d709c62b6c5aa8be312b616545ec8745040608e4148869311aa09e413b8267043e284451e87910f2e1e740f083d90e521d6c5298ba70be22f7430e813703b607643e68aef05022bf455c8aec826f095409b81070e212356349859515b6044420d8b090aae29a446888d511e61c3442887ff1022195453d8a7f0a392f9627184a316c6129a5efc7190e192f7654c8ab194fe18f23adc4f115611ca655c8aed13ca118c20445f38276045c38841e18f221e5c2ca899f0be61fd447f8a3d0f221e743ad893b03c209543f587cd15de2984394870e97b3082c2718bdf160e2f8459782c11706256c42b83870fa52d562ca8a81127620f45904b2784f2090a33bc6770f321db2579ca810cfa16542ff8764958f082c45e401d8a7e011400e80430836266c52882790d6e2b5c15982550f3219fc593879092f7100c204868714a61b9a2fec203158d03c606385d30b9a175c2fe85ff0bf6138c0788251133e23fc31f8745043e08845dd841b16aa2b6c2ab825112f61adc01c8a5114d21ba446a88d10e322bca4bdc06112f612ea5aac20b05822f84000808f14a22c3a579c1db04a918fe2518b63094d16c610184c7094d009e4cf8a6911fe265c57184ed17b2082c104874517622bcc47f899709da2f6401385ab12ae2a240ea402781ae2b8c3a2820309da2a8447f8adb17ba009c5f28adb04b62e0c4ad831110a608e42d8825b04722e0c188810300be155c012824911aa1fdc34982910c7e1c343b8813f095219dc4dc45b18b62106c13c869305222a8c3878b550e0d2f964ab8a8903a92bce118800117c22e0c2d5895b15b6215c0688bdd117a1f4c1c38111012a2c1c13c855715e52cbe1f283e7046104d609a87648fe71fcc3428135165d2f8e54484ab07b22b8a5efcbdf15b52f864ab88bd16252ec62c68bb097bf017c2d84027812a009c1cd4bdd8d622f6e1e0839a97b32b8c2518b63094d2f5e06480cd046124de4228936960f2b6c0888b070129)))) (q (q (q (ReplayFast.packedGroup 6 0x9e43fb8595127231942a1820f026a317441b869103761d0c14882f4986f30ac4d784a3094212fc206859517ee09043fb81350d0e10144228c3698cb12fc1fe840d081130de49c8ba90c6123b64768254986b093413282429507093454144af95c612bc260881291d71e6c3cc88c111d609524fcc5cf123d1ee609e89f888ef1ee423b4c2d95c612bc261881696a3129425784b315d927fe25f8a8108010f3e61b83ce857b30dc5a840d3985a034c15e488d986e2232416cc371059208e61a8822855330b406989ff0551218661a88608a4f30d429341fb81a607ea2ccc0d3185a1662351c0d30d450cde0698c2d066d03e606980f882bf30b40af4371985a034c1b8483b985a20ea005cc2d0016350c6ab4283986e0a0a23bcc3708ed318e61a8e5298c330b46a04c5f985a34fa623cc351ca91d264d789388c6722046234115822a18ea054cae301520d2c222843f0892111c53588ff0c661f8c2ca873f0a4a1e643cd89af10da19e453a87490bce2d944e581b9155d1d264368a6b0e9206e408b85350c511d26224844716111b464e48549037119f62458a748a4b0a245f440a9815219f40548ae3088a111c43689af0a4a111421f84490896111c59a45258fc6165429287490da2131c10183fc8da30cf462b8aae8cfb2b8c31986d10e7e16543f1886d135e111421f844714d611f455788050cfa2a945f4879b128212dc19e891a83bf04e420c825503be1f62368c6d1054e2e3c4b8491b88121034409467d8e7e16543f18a810eca19f45c789710bd2246a319c445087e112422584471669123e319848f0a39015602a867298bb06f41f881a118ae122c5fdc53517f629d23a4cae3088e305c3a44b3f95c6204c59f84a28e932b8c2228447098e204c55784bf18ad14963a4874718220a9c5c7852f0a49316e2e584230c51316656d83c1071d315e0de84fc963f0fc4619439987222c7c1cc452387e2148a62ac3c101a20e3a4fdc79913f5011e023803898a7126c2004c51828e1ed2054c6cb088a10fc224844b088e2bac0544c4d822e235a5f4c769095212fc5f44b89808e2fe2054c43f088a21fc0528853015216543f18c470e7e11242238a6b08f6312c56d8b89100a2dac55280d1083216f44e58831072626dc3b887d9097e20cc20082550d0e3132627c6870ec931363cd876c971321fc429847b1896111457184490896111c1018adb1856000457184c707fa16540ad87c30a062e22625c9c915b131263e1838e988f267c55085d916ad311655085d90fb9246e11c8b8f0aa214bc48d438d95c612bc409808308110ce66168c3501a60ce4411833507192d2e61b882b1695310e2a985b511e531062a98a690e151bee37d830e987f1a543834c3d900e30ee39f88c497fb0b545fe4c398a6e09520a8c845181d050e0a881430f690cd619a8e1e986f3d5c5448f58986b392461a8e49120a392a61acae10682392a3b9cd670ee52e8e34a8a8915591b4e2f385cb0da601fa15cc2b9027a2e8c45545238eba1f0430f812d0a4530ce3b285230ed1055e0a3815698632b8447f899f0f9d30be570883f183130b669a87451a6d30ae57184b7067a128a614c0c507560e42613cae309be0cf42ba4c25875603146124c1d8146154460e4b5f95c62d7c2504c1f8756307a612c72d072214ac4e588710acd308e3e18ada8e272e74780457f8876145a0c1ca510afd05ee0c1817a86131c4c1844883854612dc20447b38bae220c3d940ef81de235a5a9c26d01a2262a1cbc39716a60e52610c3c101720e4a60fc3c101720e5a5d5c9551756254a406c2391766203260ec5e914e92d961a5838e86470c8c069cc5918b62d940698ada983715f47154c1995c226bc2ca8630982f12dc1ef8575167e204a60ac3a701720e52609c87510f608e25afcb5f094d30463a3874904710c8e19180f90c9a3212607cae11336145a35ac8790d69206e45e881a830f061c0c7841c981b0eec1d0839294230e7c50849078aa2175c4834c0b8d0e1db2604c30f1aee362a603cbcd1dd92bce3d68af2980b051c200404b86be012c1b3415b82b60f72187c9ff061d0c264ff8308864b27fc192485593fe2152175c9ff05d50ce64ff8338871b27fc1c64c03896e0f642044bc38b9a2f0a600c5cd1342265a23fc47b08fd2ffe1da8ae097fb0f8422d845497f71da43b2861d022e148a5fcc0cf00be19ca5fbc0d10b9e247a5fac4b509e12fce4d785390c3d1b3e56d80690d9d2b762e587e30fb9276e05580a70aa62b7209bc9db026d248e3d38d7a9243122c39b853713c5065e0cb8923124207925f8c54d175d2f7e2a58bde954b2a945c18aa28b63220c2d84bef900a1d3411c8bed8d261e4a4b0c85112c216f25f5c553101618ba47ace3311ea38d20e0c08b03821bb248fc91f101e2b6a5b8c6ef16e21bb25f4c68708012f9e05880e712812f9655489b897c3152c38c870a96bb2d745704b918e2a2b8438c8b911581113638b871b0899015e02b840897b3169c31b4b5d96ba13f255ccae112c22ae25eac09b17a12f1e37b8a009763121c249481d8cb22072070cadb0782018433980e105d927fe6cc87f71b2d02ee4ff80bb1676345205dc0bb1a592cee68f8d211676342a5d7c5d5120d2e9e26f8b97867a0212371c80f0dc52e462c884fc96f7214c2a7823896ab16ac57f4b438736) (ReplayFast.packedGroup 6 0x1fd45584c7389c6080c5a94c639c7e318a446cb9d11191f1e3b187c698e31e9c6bb4b4596e62b42447c88f06462d146374c65938a2b624edc80f13b515764e5855c98a727ec3c74b29993604a464c48879112221c02740cd88122ca42014047819a011a0fac1f50475313e25f84b70a85097623484b304b913c6138824a84bb0ebc12e84f0860b013423583ab16e60c1258fc4bf096e2c7a2c5c58b047131363b1824082af05bc0ab4c3795c6080c2718b5e982f13e478048ed9c6638d447a88ec8c3f30dc30f4be9960a15c2302c60518c52f96062830c9723389c58e49db8d26276a0e6c1cd1a1504ce099813096330b8c58c4b759b1e0c925b5cd2918bd2d2e51c8bad14692c9e2c685a4963b38f4631430f9aee0c3a2d2c7430b49130e4d784c2861f389c6c5830f1c2528fe51d8b93147d2c360af8d4e95eb202c0324ab382be1aaa520ca53147118e62cf8638947b385471349ff9c7a318c732491b973a3d1448d49d59b160c3a498c15f1a9e358248dcf011e261ab45a548b78b2e150a458c893173a290441644c38916130a3efc535114d18b620c81b904aa122c5cf883f0fbd017e02f80b5116d055e1028156891f18b424748238cfe12a2028c05108011ec602280388def011433946a5933621dc4cb45ef94fe29ec57745c1883a0e3a2d3c3ab14922a043d885c10b1a304c0cb444b8472111e2d388b0888b1dd441140f78dce03dc09a4417906e10463a0874304710e364e583b082c725943b840a9961a2b6a031c3ff021d00ce222843f088e00cc57187ef0b2a018c2ea80a9069624041fd8c110cf605943b284bf123502a623e8447089200cc2e78ae300c602a436087ef088a10fc0b18411100a0e3462c87190a96105a1c6c7450b2a1e5429289fb12c228f4418805113fe0e32208c0a90066173c223844b15c61fbc031844908f6058c23e85d10d821654222843f18ca1cfc40281350a4a0764343867b08221ed45c785e9147a214c5b58af4881f10644198898880b2b8c19e8c16871b1d142ca876509fa1a1c62986c682cb2a0435241638b2a2a0434281630ec901de4e5895880c711f423d85950066173c22380a908962b8c3f78445087e29ac031899f11fe22044df8c7100ee1d145f48b1d12c227ea03bc6b714d608fc6328279026a1bdc5dc86870bde13f2031c47908de165401985cf088e02a42258ae30fde111421f8449080a0d2c0b2890116ca0e444ea8077071a246c25f84b315da018c3a281d90eca103c33d87d312611016054847d0d6e165401985cf088e2b8c3f78445087e11245358c71080a1d141048be90f3628f456089fb17be152c5594405888e112421f8445015200cc2e7844b15c61fbc23e8c710d6e1654535823f1856319413c8bb916ea04d43438401080a12cc5478539077a227452882b3041d2c7635b8bdf171a1bda031c23f00c60902559cb8d0e1528f63cb879d0d6e16544b08831163a271c4dd83f102c229fc3af856d056d275635b87ef0a722be20d0c7ef13aa068412a463b95b627242d5863a942b09b4068823e941f1a1c37346418d261902377cc1d04711a0629c8a510a75103635b8a4b0d010a1e4e48be480671fbc01941d98812101425f8c4e806726bc05486b7087e11142ca840d0e8a14945718c6917761e74377834b0066126c19e834712e210043438051026a1a641188a7f083227ec12d87d903b220cc2de8239050e283c51e82b68ddf02a42ca8c690d6e10343a28ae3088a10fc2238a6b08f6246c25f84b70eca19ec50a8b2718ae25c42ad86ee947b271c4dd856c942b028451e4a0181a217da377c533156618a450a813d189910362ca8ae3088a10fc2238c6918ca30ac09a8687080a1034250834b135e02a435b847b0b2a0fc45c88a010d6e19fc29c86ee940313f42998c590c52285409e8a0098e31adc29c8af898db21143184b6d92ca2db2593c903147a0fea3a7c74f164d28465088392963b26dc4e589c9163a227456d80cf08392ace2998ab30c5131ae13c8ba498d32a04633c68502693176068821698b31c6429986e8939b342c4e64c37825a188a5e1c3bd073e0e4a07ac595150203d237bc6f713a12dd656d880f0aa62132363c9b7133e0e4209bc6c70d2604da593c5a90b15273635189cc95e3172c2ec8c5882c7058c2ea87470c0e30442f4883c93f323fc161489d936e267c1c9426384c6092a41ec83d11391d262ca8748939b057c3dd4939939a0022319c8ff0c6518e607380db084618e45ba8af0920f045c09d870a8987278c29a8736895b22045e14055898612b200fc01f00a91b3643b86cd120d11fe08b861c8377175c297861e81532b8c0dd80a906960cf423f886d0b2a1d144d78445087e2abc28785250fdd143e3cd8799128111fe222843f0892112c2238b348153111c22580a915c606ec3a2820313f211fc56d8a8308f621b422284af08f211bc4d7843f08920a44557850f11fe2d941c883bd14222bb412984b304862f8c48d827915022bdc4de89dc8a1f2b8c2ca8745135e24e428784b7081a2a2420482c315022bda49ccae30e8a24e448d84bf18ae083c3fb8b2712b511fe4368595088a10fc4e4855308fe19e429287ee93f303444fc4b098aa21c1a148c9bf161106ee2228447185626bc57180a9087e112c535847b08fa21b461b834b155e2fdc186898b0482)) (q (ReplayFast.packedGroup 6 0x343e7898f01173a031c6458e949a1b12fc59f4d0992da25cc5774b99898e2e62683ca890941341606281b293bf26844ef4ceb99d608ea14fc23b053e125a1b8c37113a9340e4df85bc82a708ec2e181529a0326fc2834cff9d222f3204bc5970fc21d92043c097010d23de4038b488aff1c9c2bf44ef89de2b8a2f2c86b12410b162f288f70589069612881a499fb2e2c01b49239a9a359c491487384a221ca633c7ef18cd188e2ca899f0c4531c62e7838e86d30a8c1b447c395b608c43e1806100690dc619182c71a2a2dac6a7837118e11ace3598ac499f70e9c5ed4cf9949628da367cadb07820344367435791ca0d5a67ac0b10a6a316a3d1c7a30f411116705844499e71644674459d8b3a160265fc58d18d111a64e18cbe857f11a415f4cf185c21b4a677c45d167933b656d8a890b56144247cc69510ae107a15aca930569179646088f9058915862f2856089df131c2774ceb8b860abc2144ce9935e14e430e4ce78a721ba202bc057080116ce43685b299cb07744fd4c49883a31222b0c8070ac130f62f28c3c980f149c4314aff875610745ed4a7784fa0c4a288caff0a2102fe05f839082cb16340b2415191fe29dc4b181508dd71c64375414f92c6053a58ac67b089524de4d78936837f19fc37681bf09512aee33f8c9c90f33a3c60387608acb26bc29c85648bd7062c2738454829f257c20c853719c9051643c8318802f05140a78016869b17ac1a647619dee15ac55d45178fb21d8428b42158e8e0852580c20f08322c021fbc3f70851112e1fd844a864f0c9c43588e712851cc63988726886f10dc24a415382a62c52672c03b0dd1338e1dc8b050dd515062a0823897ab2b6c08c8bd499c3054c2188aac98930f046244cdf8a72294460988a499bb13945714cdb9aee0c9251ac3ef1469235e2a288d6991b15f4646438b815e1a0c1c54cd9949221b451f4cd78fae1f6c51a48038baa200a669c32319a530665d48c1899ab39044304a6f818a29ba669c6a716d5334642288ae91d71fdc12885950375032610580c91315111670f8759088923a647488ea999f0f04068872c999b0eac1cc4ccb878203443588b6499930e841de8394998f0e844f24cc5841608241608b730fa51b8e13c86e313152ef66a68bbc998721b42614cc190a6312a65fc5ab12ad32ee65d8b5c997b27244b049c1900a1b2c622400993822a1c40880088a470b742914cbb907e22624e8c3b115210c5e2cf879285070a0c18b413f93a2152c09f4cb98e4e32de4ab8b9f12a931163f18c44996b2a842f286a497f71f8c39f8af311ca2fea583c5af160d32ce16084f0996312fc59f48fd900a1cfc329461b95b6154c4e488fd123e186c5994caf820e22aa5ecc2c117c923f640586c511fa2ccc5ec4cad8aa22eba0b1c59302c52a4654881e50a2d0ede74783b689e302dc2784bdb81722f6a655ca0d1c5532a674883b6994f16543f181bc8ca71a443cc865293af25944eb4ca5891606e42a58a7497072e0c3c94ca38f862f6a63dc59118f500f664d803d193104fe09f870c99430c2470a4c9f858209441254c9d8e7e27ec2544c978b2a1f8c09a438b8e7e27ec3b7432f865e0e2a483c90704a91bbe24586ee8ca71e4c5c186528e432ef44ea471f8e3e1c845774803935e14bc4014c958b26324e2d185c499232d8c25149d9859a2f6a07ac7470fc603d241ec9d9107913c6128817109e1323e07c8696991b38ac630ce411645317e19e83a3073131361a3834901aa3132623c41d08a119a658d891e8cbf19a432f4add8e7e2b7247acb1d18c623d43ba81f90611307656d8553101e213260ac01f0461303e73f8e9297e32a1c49c47cd8e121d6458e465f8cbe1f323d2ca870f492f9e4cd8c0f16032df43ec495992ca2562561c0db015a2d723a7c5d10e9d21ce3b182488eaf1a0c3574523868e2b4a1d6cae10eae148a070c99f0759030e06182e301c1005e00b8013160118e631c8ada90370824009881a81e721cc05580f290ab00440078ac286e721541b942eb85d60dca42cc85510b10dae175885885070a0c1b5432f85060cba430cc4710c12c9e6238e6a9647311c73442fb85f6318205dc0bb18c10c966c8832495e334ac62f41a187e206820efc1df15c125ee066897a958f179c578489191222b8a31fc63f164520f6480883c8da717643694a638142307249dc0ed17cd24263648bf0903f2b1c56d47b18142207a2fdc0110bf51d261eb817508ba2baa26ac909164d055e1f3815684bb135412e41378e8204da05ac0b50f610ae63a48ae0825b04b415c481d935220721edc3db1275078e4378a62808f05f402340498092046c0f1805b00f52de619e8c148f8f080c3e3493595b604745bc469f95b6046c49a41b3867a0e9c29541af8c3a2f9c34f4129836606ba02ec05d02520bb255fc5ab157d0aae15587d297133234103c2d917110816102820716e5273e2d489ce983f0b341d58c1f16b630825c4c173171132361a48c8c913b20142b0c73f0fb90eb61d685611139323620e8b2f02ad1bee6bb86fa991739c473c472f840609b43974c89897e0332643cb2f094532062e985d704711a964e186a498ff16842e2475189c60824358841d0ea131d64d78a4d18e931f65978b3e86ab10641aa4c7b92ca1f620afc15f0d5131e6166860098ef09b4101898a98eb) (ReplayFast.packedGroup 6 0x27520edcc6514d2076c5e24d119a2a2daa663cb7319230eac05f432593d60c92624c3ef07d228da5c2c4e108820d1c624478587b217f2283c3af198d112e4e4850708951c3638587850e1917fe29c85fe909f29a44408a3883c321dc52881e0906b26fc4298950859f0b3c5c247918e121e4231fc0a515b6203c31f89c319211e2e40785ab0f15203642788351019343e40785ab169133e66b28d7a99e32b8c19e84b707b62e6a673c415080d32565288ce69723181c67c48f59c3e1d645c847918f2223d263fcae3040615e20f0c9a10a721a044c481e080cb29a40324c458b2a18a210ec695043a2afa5c0c12711b507762d589c303b918363f18b808c072e541538c448b7f183430185be98d7201c2d58a9298a312fc4834c478a721b922bccae3098e15e261ccc4715c52b96742836f1d0d16462c88ae487cb1a14378423d847a2b8c1f283e701a913464d784d0980320dc6084bf394b61a145ac4bbd931209525c2c45b1669222622d8aea847b2224570823d046e30aa35dc6bb08851b9e22d803308a90aae29c86e6852f0a5c1554ae58c8a259463f49079512205a444c0c50fce179c2ca8bf28e63124439848698ada1c3a320c255083230ba2dac8890529109e5f58906865308e443486c8827b16d4194813d04a903f607e864082ab05542134791866a2c720f5c8d103d623620b5c79102d61e223c5c7931a3a1e2a552c3d913ca101a45dc33d1175036606280d9126529b649987ef0b2a2e146744a598a722b9252acc39119523de47b8c6b16910dc64fd8419192a0952060c0c1008a0dc227dcadb0aa6272440785ab09f527ae1018d45177925f6349880513f6142a28dc17d0a3525364288b2a929729a45f048cb8d6e2b0453645d1938a21ac600457584f22014121456f8832214447f8d028a330824628414195c613840a08203098e0cf428c41418ba215d427087d10fae05042e585d919e22b6c5f3856f0fa21ef43e48b8f10d2214c41c88cb170223f424588a90ace295452c89c7137625344a5897c85432a242bc414187d212dc150845d029609a427081410fa2179c3e487d719e229a44368aa5194a20c417382e919f915d61f484e10542179c678833d13d615d4104820b114629a441888fd1a1e17542e886069a1f117425b814b10da09a46524575867a13842ba49eb87d21384101845093cf279c4f542a18bce05fc2e58adb05422a8e174801e85430a842ec84e719e221b40a08a6900061f442f387c90fae33f4173833b071e272c202889115122a8a67ec4e715c60cf45fd42a185422b8a423c289091e29f452c884697f72b8c160857495472a8c19fc9bd03710a8600a82c109ce0cfc2ba414189ce1d2417482e702822b845fd8ae3067a2e6a0a5c14b05412fee25b8ae28efb297c53288c08283172c273874905c20b5c17482e70efa21c41eb81410fa21f2456d8ba9120a2b8c5cd8cf50582341c25f84b7137a16544d78c2f194e2fec5058cc28efb05040bf84e715c61d2443883d70fa21ef43e482d705c20b9c17482c119fa341c4de85cb15b633d42ca89af0efa30ac2538cc3127612fc5058bfa99fb0d2420e815907c133d6659891585d22452665c2d70bd52efe16b8c2897372b8c16084a691572e6c45541418282080c571414195c61f443de84e107d2131c5df833d06922b842ca83fd0eca1a1c0a088a30e912efe270845e9703163c5c043e184620f846284a7391ca29ca277cae3096e0f64277488b898e0f645df45458ec60c32294c5290a8a0a52416ce651cfe222c37c88931a1e20b265dcadb04f216ac31b4cad8fee094429d4c918b562c0a43fc8a90b1e122a41ec87f1079129e5718c91094d308e1ec82a18476170c1504ad18d2a05743c442ff8a7a0bfc45548af907e22ba478c8f10dcd0046008800f0aae154c6118ad096730cf467d48a9915222b23afc17515d50bee17d8d1f01760ab467b8b391a4115fe2bf8ae08b4f169c57043ad8ebe0eb257fc2cd15fd313657089af19752c065808ae08f871f0c56d4675814e19d21b8c01119f90cde19b837096b702bc67a48eb933623aa1c5c0ed071521ee5ad8c4c8d4b23fc352460b8156182a1cbc9bf072d1e8e050887a8447088c3d14c7b9682332a00bc00f002d1b263648cac939f240c4e74b8398f62b820b1c16315c1270639f89c095bb201c56e4ac381ce2b0a2bccae30af21282165c2cb1a21021e05980868a172e0c3c8415182a22b82171c2e30a152fc640a8bf08a470fac291474f92061d3a223c903088d206e007881a81e7029407943c7936e0f1a5f3c4df05ae317a446cee7111916765f38ae085bb0b7417181ff05ba08043b1815a8b07160c2ce4d238e8a12fc251468995121a22098c13115c134763a28a8909411fe63fc863c9a371fdc3f382448f870f043e14b3188522cc4212473b91462e9a2b4ca510a7215a2305c31514a2110a2e3c73b0dd115361d2839d13c90e5e4e589c90b8e0e5a150c2a1019904ce56d854d0bc2182a098c29906bd04be0988133025e170a68cc7ef15f1110e33d8b588883139c68c403595b60f040348034810b3c6c2218441010933be1eb84e705c233ba68cc2e118a919f6534867c9a2f2b841d3808906bd19d634786749a27122c43687df13b922a65b788a8975f163c3d6487b90f60a9c5d74cb591fe32d2688c2b10525))) (q (q (ReplayFast.packedGroup 6 0x2b8415184b706bd0466105820905bd026e40487fd0bdd006e56d809b0232106a00cc01b00322b6c1ff80b9099527664df8bd28d47273c6858c8318de19343518b3a87470cf41d189d88e571c64395440589be1012437c67b0ed90cc6630833110dd2ef629b82b2967f23fc1074abf898a130457645db9826176a11ec23d1795277669f8bbc91af294462c47898fc631120b5c4b7167d019e2ab88d68043019c5708ae315420cf466e83d9153e2a6c39f886d096e2cfc0ea84c516262afc402816b0a161e242d7802080cf2b8c1ec8ae119ba1cfc40280670f3631fc285406795c60f64524886d155e019c570873f100a2b8c19e86531a1a2bda033c9dd16de0202010ca69004229d42ab8adb0d9623f469389cb1376230452187e3115203441528395012a042c6ad80670a9935ee2718d309af318740b48bc09aef228c3a44d7583162baa6b9c9b70746150a384ce150e111d1e13c8807047d0b6e1608ba4831f0b6c0c7874696c71edc373442188422d8c2124b55900e2d5254ac0b7152910de25f84a683e307c421b4ccd85ae3332230c46103fd35be66a833510b51a7e630886f066b0cd471344cf95b60f0434f40b395b6027403483ff0166133a330c0c1046115c612a8ac10a6604e433085709aa71fdc3f08240805f00bc26882389aa3064c02c4b3b961a1eea578c4e107be1152155ca5b05550c8e1918b6b15e22cec34b4d4f8b562f82698c0d104e208fa690c7a71811345e26382d9083a08142718b5e99a726fc0bb4cbb95c20a8c25b8d168b8f14dc2e3495996d62d3c07c45a18b4225624f0ca5b13c131b65708a810fa9235e034870681df122c077848b11ae0202633c4110f192f864e48b2a94b31fbc52c4b478d2e2aca474c8e913f52c9e422899b11591f4e4df87d2964716545408c66954714e44d088a680eb101c5a3840280af220c02b8074941b358466d40f981f22dac5788b3b191d273e6b58d3685730ae457049cd99ee1eec66942b9908a2a0460c82b892fb20ec4e648898d521bc44248d691add07ee6b581fa90df390c59148619c862c9a42dce4310c120d67208b26901b283442d47f9941a38b22bec57d10b50bee17d8d508ebb0bec6a9400b85f6002a05dc0bb1aa11bc605d8d528d5302ec00540d381a61aa2355c0d30d551a9e0698d4e86470c8c35342c786460b1a07cc0f90d4d169e1d385a681b7036c3784603901a08e21d6c5cd1a6108ae39f8602844b1d741d6421b844a086c115851d10d6250a0adc76302b503f620880fc89d7138c275474787ae2222008c2d9002110263a3897c80df31b4570406b80de01ac20984088ceb0b345f045c5921620d22b7cd2115b514661f3851887bb03b42b742d184e232ea060c2d1018102ae055867482df05bc1ee4115822a2b6a236c5a30b890ece1d9846c8f47293c54c89a50ff1033e0678aa28c1702943d140a7814e182a00bc185002d1b2643786c8932f1d0c4e748a193862ecc4cb489f8a6e228444f8b0096af21ac5ab44f19ada138c2788cb3068e0b226b8c3fd041d1bc6560867f0de12f165348bc4939b21244e64d638a621432447c88f1b06358c6a982eb16ea35144914d6f96ea0baa4e6c9cd05d51ec644287b09adb01140c482d917f135ae07c82c68f63153c3d84d699ab21e9c67c4c3d954230f26b3cc851acb1e6c2c84d638016354c42445b7900a16da1eec15907b9357e70f8e270c09223677388650df21e7c4464d5d92ca05a465b4d5b8a7225ea23fc10708fd043e030810e9aaf0eac16b839282ef2e040bb48ab89c634123efc2d708691de65e48b290ef21a8226cc48b11561f7a1f0c6610cb6251a0bdc17b07c1132e02d84d88627132c1894d5595b602dc1368bd498db2a0463645798af22b8a6a5c5ab138625425c0cb8111a11f4e4358ca48b8b164c3cd89650b890fde1fb87d29a93164c63446218a721882631c2d7145e24da62dca9f1536123a5e9c881121e0cf45e9899697ff1f8c2ca8c5a81fb08e433d80fc8eeb2c7463183350ee92f861d58bda87930f242418312838b14dc0e2413197fe04c25d8c2b117610d5e4d78356911f02ec17d82ad058e342c4478cf683ff0b5c26f845482b707fc0ad823097bf2f845c68bde91e302940508a5b0a6223c26a3c7f70fc20912275c3c101a20cf41cd4283865e13ac141460185c2180215bca4b056d350e2d786ce9a830d2c2514d3f935e17fa2bcc3e90af134e65708d39006534f615288a49a77154c4078d2e9a730a942a14c2187560b346104c65910231920edc88103b534de68587bb1a2127364918b7490bb19442e248399a8a248a280ca491072140223cc9b70a5511be237847915d90bfe15282fe89af2734355442f855e10bc598446d84a6135c2368bf490b7216c42e83351c5534d61008b389a67351449145c1878202e42e0469786461a5a489c553101e244a698c553101e27144408913922623ca697c5ab1392190a3d0c2a50801112e1a5896087171f8c2ca8a810715088e22385e90895008647188e1044600843d04d2d8d122b9a695c2e705d20b022e0c20105c61702694c85110da2342693c86d1949349643681b89a4301a41e080a89a3f0f043a8421d95120872420c1af05d91f7e24587df108127ae19e81d48c2329242e58745100e190c323860f0c1218443098ad713f60a224eacd8313d6) (ReplayFast.packedGroup 6 0x14e402885690d0e217c374810b10c2149c07d888d010a10041528d87114a21fc33c88e309161c5c30981158ac6324a07dce851d0e1f144b9803a80a32b8425b82a305ee014411540f583f62daa05fc3ab017e0e441028450812f2b8c2718ae3018a025c43882b910ee2e5a04bc097135e29241c5874f107a183407a848b047214bc66840cb90da122c2f34097812e045444085d9154226845ab890b121a0a9c51b873f01f5025e0628097019621b439f83eb175a1f8c07d86070b120a244f386791151025e57184e307d60fbc57189ef13d2025a065cae3180a0f8c06585ab100e136457083a715c60cf4276839513960fac5138a1714e61cfc1f7833f0d12341c274860d0c222bdc368407d900a1cfc47e8ca50f36168c4de850b08162a1458986950dfe12d425884ff14ea215c28e803f083e001c03e44e995c60cf416440cb95b61cfc1f58a27153e2a6c5d680cb180a13c457140cb93d227b406544d995c62b842768d0487d7045466c8a68869b382c421422b95c20cf41698089198d06e653981b8812f2b8419e83ab1b12025c26541c1939223620cac9cb137e20c45b289d0830f022c0ca81bf04a90456571818707c604520c3c7e10d820aaa08ac11509be2b8a08ac22b15c6061c56d811502ae29244368638822b2b8c0c38adb09b2172c08a4187857221b41158187108a055c52481c1122a02e440f82e719650706540873f11fe266c59389d715ee122a0c3c22b15021cfc3f0884514b6061c34287e1108a0e9c19e8397150223fc4cd834d13ae07020c3cbe70902061a0e0c8f114b61b044b0860703822782115cae304562b841f484d902ae21b45248141067a2b6c4e488070e7e0fac31d86450c1e1f8c5d8808089b32b6c26c84e910e20ba416b82e70b96296c34287e1067a2b6c403873f0c76191430786090c260b046238ad7114e10dc32a44e98fc21b042b080c5174d08ae57080b9045613a440fcb9715c513a617382e915c22b8c19e8bfa84572b8c2748805122a32cc000822a89d31f8436082aa89b313a456d883510da13a45e48adb100e16ac4e4873f0fc6172c40f893d0c12183c30984d90f320a2241ac5cb0229192e56d85ab1392192c0a484bb0772278a08acae115022b6c40385ab13920fac08a86090c1e184c1c58bff083220d25e4caa115c60b5c0628ba689d32b8c05c8aa109d22f246318b9705712f262748c0501722a845708ba705ce33d25d8cd2d18d5237639f8c18879326fc42988dc84fb131413e83c8864f0a94193491d9766247411c46e591ca1b9446c4b89917a2ec41184b558b961f8c39f85ab100e139c4e4864715c60f7c22e8b291aea0b9c1748cfd058210745cd8ae11a0e12fc2ca894d15e5191e2a486471a5d00de1a4841d040200da594c20902dd28366ac87a7141903ee3f1860b0e0603ea2f3ca7514d10af67738f4515c6399c73f8e93018e2e7415e8eed179a179c747482d8eb2387c60d8cd51dee15ac7738f451c2623d419a882d0ef639c4446416b95c60cf40b546bf97922ca4611443d8d7e10f2573c45b19952b7e52885e4957729443b3892090c3382c70f8759191918e640385cb071618e426145e593361792421ce1311e920d642186308ae72a245af4335906a0cd44304357935e0d5c30f414387da050a065c0cb11510f3e3658572857b0af427283ce92571f8405780ed157522c670f8cab116117f627185fc8c0b3854713860491772b8420c817491631d6463047dd8f4e35645868d610df635145594127824e32ba2f3ce711cf116363788d3306490cfe635833e862f1e6c18b4585818e3d1445843eb96aa2b6a05fc3eb07da02fa0abc47d07d2055a07fcbb30b0903ee07f80fb0fb911865d981dc830f1d9c6348ae712561cda0bac58d12061dc20b9c2e119f5055e0ba8460822f0f640c381fe820f0ff42d1840a8037006c2fe82b88037080c1ec84c70e7e1f8c2ab88bb15c216544d783fd022e179c2e58adb04f61c94083893b02ae2d7c61c8b89194e2bcc0b9800308fe006c58585c310e22b7a08bc3d9098e22ec57083fd135e165439f87e3022e1c9462b41078fc615a40538a510d82041c6c241ff88fa116c0ff40bf9a2e02fa1aac8ff06a90d5e1ab8afb906e2e3a56fc9af0b2a131c39283fd041e2bec093853515be07623c8c3090f21348623184948bfb0f642fe457b95b60f04090857a8b0b161411c415f82be348268ac9a108f11dd63ba8e6492b334544ac4d898e8a30aa60cc8c10a15211e52b86e88d072b8c1f484df1871123e57089af054a306457d40cb8fc6123c423876b0b1e1a0c245403195b60f0410080cb006117f619e84b70bf9361e15282a3115136162ea8ae1135e2e3c1fd883716012c7658e8860821726ac47088a6806300c40854d81934221dc4504c7d95c612dc63e4a379492181c51b4d7f88c607626becce119d5356e6a289229a1b0b4c4614a77898a0f1453b4cdd854612dc025408995c20ed404484ca866332ac1984c759c261a7a508cb731421049668b8434820f049408386e898b72c340af46e5824a041c3724c4591460e62602c68509e5211e3f1828918b6211a5e9ca9b18e91a7e3fc869e8f1326bc3c444d389a6110c5c7482d9cba20b259dca5f148a28e2155c6850555045e08b81070f110f9e1f38c048ffb0b5422a436795c20a8c25b83668997)) (q (ReplayFast.packedGroup 6 0x12dc50c8a51083629440c6868516b1106e03a868716b1037654a85ad0fee03742318a5118061a14372841a899f2b6c570833d0032138c25b87851b06321450c8cf701f235146a68721045622ac44784b11d36294478d86b719ee03e46b586f112462dd4705882d0d0a2d62115c0b715c2138c5cb833d04560b240c28d7a86d3053c52b8726816702cc5c4417390121e92046cee71dee15ac26c401d875612dc19e808d003a0da200cc1730c660062265ca691a4d02e656d80b9099d124e57182e309c633c221ec76109e90e5e53487d286f306140608ae111aa0f440448b8a86a71ccc24942c5858a250a17ccaeb07360ef422c42f79dce0fac41286f919fe0de2179c80d0a4d07b6198832e83c72b841da84ca80f703e45a780f480af0d4c278802280932b8425b83b505460d9c13e82f705e60be431580570d0e046c02d804900f607b43764173803230f456d8ae307b22b8419e83a7096e10f40f184df0e7e05cc589839709e61d24042441b86c20d7c2cb879500462eac2d785a30836155c25d44f5879a0cc2279c43d15c20b9c1748cfc887b006455084f686f33bb421e436395c202341bc836289e3000c29b84e98b8625ea26dc86311721be42c2414f829e19fc3988b7089b3119c48d443d9dce10f455e86ad06620cbc25c84d38ad6119a25aceed087912c670f875910bd124e2e3825489130b0c20c89cb173e2c1c4aa437f9d1e0dfa23bc4f91e05119e5ce8894887b2e7478144059cfe3a521f5ce7d10cd0f9e354884a8017002c42543dd9076212a1e4c6a910910ebe0058848871720ec424433f9e8a226a19dcf4510550cc67a28476862f165c2c042e58b9a3602029c43100ea014c556400d801a2d12076c5d913b1036e07680da859f21f41e442a793d62b8a13eccdd15c105d60ba8ae084f7136c53b4227869232ea10dc2270435028605080a30c7d08161eb82ce83f7175421e41f1867634320f1c40515c505ae3518ada82bb0b946a840d388ca07c205fc0bf01a504a60bc8518823b02c41ee40c1801a030207dc331116102fe19186a680fb149c6b48b7510c201f200cc01915c501de23e8ae68043294437e4019818a138c00c8077004203ec03b873f0032272426383d9004202fc495890512c2080c1fe87670036095207dc3e30e7e27243f086c114a2078c0df80fb120a258403980ad0b4232744298b1481f7131c61b40cb85263c6a03bc4e3003216ac403873f0042272403b8019139216ac403873f00422a24205894d003627ea03bc9eb00ee24144b087e30b96191c4fd85910f2604a412a407787b2204c25f88070e7e1f8c2e58647175e329c320407390da03ec12a40518b4223e418b40439ada0b0200dc8070b96191a00ccadb008609ec05c83d9098e00642678bd50135006602183e310da010c0ae84c707b22b6c01087e10d82294400d84890e7a124c039843110ae0ffc2b480a70a721ba437a8adb017209ec30583fb00a2170c001805b0032106417685af00ed014613480ca8037294436087e107b2010c01084ed15362a7c0b584f30ad2029c29c801b0b2a26bc0a786e90c160fec3b885170eaa20dc5c782390f12160c09d89408087138c56d805100861d241738cf48087010c27b409b890e35f2028c05110da010c010892b14a21b043f0873f0a7226bc4ee855f0216134c3b3809b187503ee24589fc80a32b6c3608051067a1f8408e405189c62b6c0218ccd09ed010e0288b9309da2b6c05c802101f60d241a387db0f7e09c45c58997023a07ec5948c9f0b82010c5fc8871040907ee56d80fb172601443df811d0fb62a7c54d80211256294439f886d0a7216544d781fb13b90476010890509e235b420e8a511256206c44f8a0e81f70f6454f8a9b09da1cfc56d802110da12bc3e580fb067e0f0462a86cf08ce09f4358823d0b5e0ebc683811d0f1e0a041628a51054d0cfe07d80210fb6265c4368204854f27f4345429388ba228c3af420594a22abc29c8d3f09a2102419441fb8216157c3c48657165903ee1ec84ed0e7e2b6c05c8c1f0e5a0b2427889cb1a0e021203ecf451d3639c4446405195b602e427681b316f20f144e5833d19920e9c4c88a9f15360f64534807c804300844558ae08043138c028802116aa0084028874905ce33d456d4021804213da04bce0b105901462718050810b1f8443686b3100a2abc53489bd1a49014657086c100421f8404b83d9018a2e5c67b82ad0d5212dc19e8e5d02d6129c7388d5900a21e9c705884b0ad22b7464280f90de216346ad837310c215f429380851e360ba41738cfc810b294429c86e91e8a21b474d888d1a563a1474387c509ea2cec4b989890e6a2994511402189da2b841ec816b13d62a246c4833d074e03140d98991072a272c01085cb100e31ac4de864709761c14692402189da2b841d3833d012e0f640b580c5072a272c0d9899113d612dc253808501f6131456d8cc9153e2a6c57080210e0201f207dc3d915c212dc19e846b0546014444183e708260a4c648408589da2b841ec816b13d62a246c4833d074e03140d98991072a272c04285cb100e31ac4de86471a4a1c1425d4085812e2b8419e8cf7055a321407c86f11ab613b41ec816b0f4e3564354884b096e129c2c683730fc203140d98e1f074e26445cb8e711e8a2a7c54d8b931cba3a6c52884f30eb2) (ReplayFast.packedGroup 6 0x6544df80dd11fe21dc0c48185016606341ec8adb016e121c0348271078215bc01a857b083a26545e585af08da010c08d82750f32170c04d83ff15120abc59585c50842232434a88ef18cd06fe12480c31749039656d8271016e065412481bf1749030e1048adb00d209c405b83c1018610740188bcb01ca2f6a0dfcadb0186347a0cac189030a2b6c13880b71a3e0f0420e8245072a03945e5418789c6061a059c3d9090e10bc44580b2830f006400e80c115b609c40c38adb003a03041048afe830f2e940c28afe82cb054c0468e5b018e03ec45c4153896e0f44253401d89c60072038c83d0d0a2a040b2818680bf1e64411405b84120b246b6841c808701cc5288961078e2482020c02112ee251c4dc89b10b91007600c8adb016e09c400e85f701ba062c0218041093a0d2c28f82490fee082c3a283e908fa121402f886d14a225dc02d801915b6037405b85f70e8a09c40c582490fee25dc242820b00be2a046a488450902065412a405b82a61ebc53d8a7f15b609c405b826912ca11b43cd81211aba12a4543868700e2016c17689cb0b7a215c5a686950a16070c28e853913c5054e02f848b13c6228c20e853f17f101c62e18153007e01c42014195914606544b04043808600720c3c3151496061a021c01915b609c405b818b04921fdc2fb820b0e8a0fa423e848501ba017c4368a5112ee010c056846d0f5e1e6c09086890952122433d83fb1222245c18c40438bca24844d88c44803b03743bd8e71038a15ac7738f1b1dee321400c8adb143233dc07c888f1b0635ac37880b704e235144918b750962353470f81bf0a3e2e943908cab06f2218c00e833d1cb622c445c835b11260cfc19783310d5a3c4c38983b71cf20d1c73280430699007606e877b1ce2321400c8adb143233dc07c888f1b0635ac37880b704e235144918b75096235340df851f0e42387c655837910c62e9410582090e8a092412b87f70b5a07142b583d91dce3c6c77b84af04f600646c18c8515b6286467b80f91ad61bc405b82711a8a248c5ba888f09623c6c0e281bf174a353428f8721012e26fc06e88ff07b212bc10582090e8a09243fb85ad03aa12dc54484c5003a037447f8adb0e8a2df449387951a0632dc42b85a315be0a8c6b68cc4803b1d9c49f8adf05860ed4151800316e600741cd83bd08c6125a13dce5b116222e41ad8893067e0cbc19886ad1e261c4c1db8e791cca0d341d5804316e60a6c1cd8595077a0f144f28d7e837f03743bd8e71190a006456d8a1919ee03e44478d831ad61bc46a2892316ea12c46a68e1f030a062413d832d0e4232ac1bc8863083a037400c8d83190a2b6c50c8cf701f235ac37880b71a8a248c5ba888f09623c6c0e2827b103235341968721012e23fc4df886d03120b043a2818d0ef639c42b583d91dce3bdc17c80191b06321456d8a1919ee03e46b586f1016e35144918b75111e12c478d81c504f620646a6832d0e42025c4df886d03120b040008745031a03743bd8e710ad60f647738ef7097e1a2440988ff05b603740e283d90032360c6428adb143233dc07c8d6b0de202dc6a2892316ea223c2588f1b04f620646a6832d0e42025c47f868910da06241608745031a249c65b8a510b521fbc0df42db9cb622c445c835b11260cfc19783310d5a3c4c38983b71cf239941a6829b198a215c035895114a60b6a17cc2f910da0f640ea84b7053a2a2420d8a530802165434387ef0269106e47f87ef172a06fa17cce5b116222e41ad8893067e0cbc19886ad1e261c4c1db8e791cca0d3414d8cc510ae16544cf87a3186206845c082f9051d0de63ac8cd485f3257c3be41bf937e00040df82c3161e175c29442db8fde16a44df81bf05862c3c2eb8528812f3a6c164809684f700640c4818501ba07147738f1b190a2b6c50c8cf701f2223c6c18d450962088420e877b1ce215ac1ec8ef719ee03e46b586f112462dd46a684a708a212fc25b87211cb6149c458886311720d6c449833f065e0cc43568f130e26031c74d811d11fe29440b182da838b2c8c06ec0dd00322b6c0c584e1016e17dc1388ae1090a082c2d681c480bf017c5fe41c587d211f419e83a704f6228c25782f8807725cc011896d0076071206ec4e315b6006457080dd04e20de457080dd031233c21bccba50412082c69a40dd81ba00646c18c8515b6286467b80f91ad61bc46a2892316ea3974430888f1c1615f42938a511a9a0f642b58ef715c23c6c63f8e710e420fac70988f51cca39e4202837915b6006426780dd0032360c6428adb143233dc07c8d6b0de235144918b751cba21847058d4d15c20f6463f87211c2623d473284b71ce239e4202888f0afa149c1f5856b1dee3c6c0c6818503120f445cd83a7053a0d7c0258361083629440c6868516b1106e773835b11260cfc19783310d5a3c4c38983b708363a1a267ca951432294426786850ff61b0c35e8b9512390de6773835b11260cfc19783310d5a3c4c38983b71d0a3a1c4ba896f05b714e446540dd80322b6c13880dd15c2030446a837905b5136652888ca88371fbc340805681bb133c44089bf15c200641ec84b705460ed456d80b704e2286419e8c2b1ada0a9c5f18b9b095e1d1466284c505a6215c209839b077a037456d8ae1067a35b41ec82a318560a9c662841315c200640c68adb07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x351405d83c906d6217c2938ae1074e0cf406284e5172e3a6c77b8e710e8a080c10582c11ad222f40368b7510c20fac0258a510d0a2d62025cee70ad612dc37c889300960d841af8597067e0cbc19886ad0fde2eec78980570e263a1c3cf40699cca010e7898e7906762f3c1978eed0879001e00e8007008623fc03484ac80e320f42088070808b23fc5778727150a11a2021c069000e1dec0218c831ad6387c73880191b063a6c27180c51a8a02ec02288190fee094467b80f912fa248c6a68b75096201e40218c831ad600646a280bb1b06138c06280451032094467b80f912fa248c5ba84b11a9a001c74d80690ef6387c738818b031a06140c48f1b024a10d4390887116e632ac1bc88630112097c12887f715f214b407240899dce1be40b240798a262e943908cab06f2218c03c80c509c600743428a81149620f465f80a3062a181c11c866b04c2063c3ef40799dce0f6437c8c2b03fe396c78d80fb1172031c04640458086001c271877b190639c4591804480eb16ac2e28411023501a60218069132a247a034c06907b215ac77384e51dee001c3bd8043190635ac70f8e710032360c74d80c51a8a02ec022881904a233dc07c897d124635345ba84b100ea010c6418d6b0032351405d8d8309ca031473880070ef601a4022881904a233dc07c897d12462dd42588d4d1d3615ac7738ef71c3e062c0c281891e3604943908cab06f2218c37c889302a6396c07d88b9018e1c4c78986ad09720cc4197407583fe144c78d872119560de443186f9112630ac72d80fb1172031c3898f130d5a12e4198832e808b35ac00c8d4501760e2c0628e9b0ad63b9c77b8d830406082410582c91ad22dcc20e833d022e2dd40c480450ce6396c78d83730962149c43186f911260cfc19783310d5a3c4c38980c7117222c44ea80f919ee29bc0e540699646001e271800680b723a40b6402399ca25aa003cae1067a006406283b5000e16b401184b70546089c1b383d900d2082402d810114de0944235807904e61d6a02dc023000e0f64570833d03c6165c00c84b717c60ed41b38227054603142d6801d026208240808a5100f2016c1248273095e1ca2034c4b7067a129a02dc2090e8a016c2d585c5062a1fdc06e808b04b629c2011c019018a001c289801d0262010c0118be514de01343a28209041609e45b9806900ea0c5400080bd0aae213203ac04904f2055c2d5888113922e443038a99153a26544c6866f0c762ed45428648804704c400c80c5000e2b8419e801d008601d400381310086008a03ac819086e1d1c3f985cd01ed01a62c48820809327242f1854f05a1008e00c80c504122b8419e820b02021d1452586850a2616b400e85ab076a272425b82a306ce0f640ea84af17c601e406184c50092118c3fb8bf506a22afc4f28ad119c62a4c23a84250046026a003cae1067a031400e85ab026222041da89c9031606340b881850312001c00c818902e20634570833d018a00740988a4b00d22b8419e85ab0e8a082c16088bd0fde0222034c819086e096430a87f2800f12dc151822706ce0f645f18b731716040452888c3016601e442b8b3b1472254c532896d12e60ddc0ea8153098a104c3a282210e5201d4003868715de1fc4034413189c62b8419e82c9096e129a07bc6090c75028e4e480a3014a153c36180f705a1010e271804281cb20f418a8b90816f104411c81ad0f25016e48685a480931a145258068808700641388043009235b420e4049803a006450c80b704e2012407282490fee2e9402d8d6d0e8a04741ec888100be177c1608001062a04c4344876704aa19b42a488570916070208dc5df0b56171418a813081cb006413880430312107400c8189003a286405b82710086012407283d9023606346a381870e8213542d58d1d1a9e17145bd8411163614b42da418782621074683413180be135444088ff0b561714234828712c6257c09880a30cf62c3c25e84a9149e05843be8a9d102a24e2098cb1b0a81046e160841d0e8a220447f85ab1392165433688570b422f842de811b150a2a1c344895f0fd21fc41478bb70efa19c208dc05f023a220447f85ab139216845f085bd04aa2a14543868912be15245c0828f03d61e5c3be843b02c22f72080c3ab16e60e6a072c0190312007405b82710086016c21a841d048a2dcc396810101d61d2a034c36100d20d7a024c019016e09c40248249008635b406ecae107a203ac0f140c395c212dc2d581e31626165c2e2882106290226525868515c22be4044861507a50226570829902620d8458980698b2e022a024ca510092006450c8a51031a1a145ac4049803209c40218ae103120f441ec84b7162602245c58069031a129c3a287ef03c6165c57083b506ce12dc13e83d9003a16ac0248795117e015c04d40b383e2263442b8d4a8137215c5d5408b81161db43ca802313f621445d54069803208aa021c18504122e9201ac99d0fe22ac2018ccad0a62104200ec4e300322b6c00e8271016e026c0c38019003a039456d8189030a03744cd80b7090e01a4138803101ba006456d801d01ca21dc0c68221031206145288035164a0fbc0c58a3904e215bc20e85af1a0e010a018c81905820ac456d83c100620c9c291409b8492030c5d24043937e231c595403580322b6c05b801d04e206fc0c38019003a) (q (ReplayFast.packedGroup 6 0x353c4a68901116a27ec253894313c612fc48c853108220a3a020c4e315122d7a01fc01d000e006406284e3090e080c35880410b5a0f64024834b16ca14ac1df831d0a0e00fc2128a890d2a343a024c3d90032138c0038041009221b400e85ab04121d144e488ab15c20314528806d00f21fdc3f487f104860d44011802d150a2a1c55a803680931ac410480c509c6030421a4041800e1ac4105820911562b8406284e3090e00740c48b8b086a107445e82b10a4621b423c82a5128622d46a78a8907ee2c4a01dc54f0a6218dc0828258800f001c01d88ff0032243c1ec8ae1096e12ac2638041003a16ac544825102e203140d2835100922d245d986928077001c01d85d10039012e4c2868c800f00640208171003a138c5378be507c609e402b80070eb2387c70580191b06010450c8c831ad6351405d83c906d6217c1f187a71ab233e45ba84e302e22f94105820914de09e40f3886d003a01d40258041003221b4271817117ca29bc13c874507b200b419e82b88097012c02840578e8a21b44e4805680eb1d142718ae1067a0f64016404b87b2032a020c03b10da0104025890d12160c5400e898f1302297405388a08097010401d85d10039010670f80070eb2382c00c8d8319ee0ab46a280bb07920dac42f80c509c63a6c77b8e7100821dec0258ee70ad60f6403a808b00320314271807510321fdc02583d9000e01043bd8e1f0eb2382c6c18cf7055a351405d83c906d6217c0c5818d030a062478d841d1a0e00c43928c2b1cb601f2045cd310a2630ac6418d691cb603e45ba852710c2353443188b90e421be4063834d11261c4c7328f131cf22f3c7768761079a022203ac041000e1d14048806d0fde025a025c041000e21b449b404189c62b840208ae1018a00ec104820b0e7613da020c3d9185500ee003886d003a272400c803b018a01d450c81a504f216ac0208a7311ca0ee450389e28083001c01d8041133623fc2728019018a01d40b88513034a09e400e830d0e8a0f6454e8a9900962a1452880790fd21b842d94075800e00ec020801911fe0314272801d07b201d4020803b000e00741ec874511fe1fbc03c407590321fdc03c8741003223fc06284e510321fdc00e84d514a22a7454c89c9132a022c436818d030a062452e841d1a0e01d2045cba500920b442088b7b0b7a03cc514814e80db21b454b403b80762b8427283d9185500ee020898d003200ec50c825102e22b84020801d13920f6425b806c809716ac0ee8c52807701044c68ae1096e0f64025800700320104272801d1392022c3a2886d139200ec50f8a7315c212dc1ec85ab153a2a642728995067a0a9c2578b13098a171423481dd062a27ec18b840b16ce20041b78d09050226ca01dcb17043e1fdc57084b707b229443a285ab153a2a64272886d1392260c19e82a713122c4c23481dd12a200ec4fd82a5081622b410d88010a3a22cc2b18213127e12ea045ca9500db080c3a285ab09ca03144ca833d06a22c4c5da404b8032082c1048ae10082139400e818d166e06241198b8b07a222f425b829d162600ee1b08a5104061d142d58ae1153a2a644c683a708d20d7c4b9803b12da165c3cc867f1526022c3c68801091a06c40da80e8808301b41ec856b1dce012c3bd80191a8a031474d84e51dee001c3ac8e0b1c3e39c46c187a70082144c6ac83dd06d6217c04d8e1f000e1d6470580191b061e9c6a284e5018a01042898d5907ba0dac42f806d07b2012c436801d13921d14104820b0146079c50c8251034a0a4c64183511e3635ac05d8d6916ea01445288ad90aa6256c4a7864a8147006410582091c3e001c3ac8e0b1b061e9c6a284e5018a01042898d5907ba0dac42f85ad00da0f640258e9b19ee0ab405d8d6916ea024448284af0146240448183150e8a21b43fb8021012d028e54a8249190609cc07c89d5105a3c6c23e88a3072217ac1d08458813734c45f28c8319ee30ac6b580f91cb602ec4918d4d0a4e2dd4390886310c20d3437c88b91cca224c0638e790e262f3c7898eed0ec20f3404440518e8a0f6474d886d139200b424e882d13aa34440e68a6912b60144693409794a221b42ca85651a7e245c5794091800e1d141ec801d0fde01e2044c33b03d901e64e4896114a216ac436805f00e6164c55485a10f3611b44b287670c9e21743b68a89150a2a1c42b8a7f0bde147401f8a5f13c610cc36a87e480830f640258019018a1394003801d031a05c40c28b370312107402085ab0e8a0b040008078808320646a38d071a9e214c0188903014e199a018c01d1a9e214c436802114a2272455482870062010203cc7b1014e199c1fd809080db001c025886d126d012e2728ae100f2387c00387591c1600646c184e5018a012c28987a71a8a35641ee836b10be00742d58ae1067a27243a2806d15c20064062874509ca012c289833d10da00744e4808904a20d441ec802d00ad022635b868514922d62036c4b717c601b41288351137a2a4c265407987b230aa036cae1067a12dc00c80c50a262f8c10582090e763c6c3a2801d0b560e9c6a2886d1b0633dc52882ad017635a45ba809713aa03e46418a9501d60d7c6c386791781015e56c855314d2256c4a7814914e9012e003801902e203142728ae1172e2e1c0c48185031a054c72e8e1f0eb2382c6c18cf7055a) (ReplayFast.packedGroup 6 0x384c63a88b9006239e473287cd0612135c3f7853914a21adc0f2c0db0d4103ae0d289af0b2a13dc26f82e1184e078c3f186cb113a2b1c1a5893b19de14e452886e90d7603ac56041e39266309c26f83df135e16542e78cef0fde14e45368adb088203e41a5823f14a224ec13c850d0cfe0acc465809f097e1d5448389bc824f29b41e08271024e2f2a0e9cef71b063a6c1ec856b185639c472d852709b631d43908d451a99073627182b9067a12dc25341c58a7217fc26c41c3862a07820e0c58f0f3635e20dfc6b703c1065e0cb8bf283730c545f941b58a721fbc1558501062906ae2c48554835306a40d587a10be106c612a858f0a2906962718ae1067a12dc25341978a722ba42808589062906560a38aa4831f322c202416b9ce20faa03dcadb0c9a320c6378d4d00f605aa0c5c501047103e617080f88313027c57040c18d0e03020c3c34706922e2c6bd40ed954203b20bbc9cb078205da0c2c445057905b640286c902b1059619e8359073103ce1de80f282b308e43a686930a1504be29c89f2824f26bc4368d1b024e04ba0a7c4c9182901fe17084e700fd052643b8a51154505162e686a4826321d4268412f94a21a044ee41278cb633ca092c0bb0791048e2ab871082370b84088c0d1078201fa079c39d07350176079805d047504161ac834f194504061dd839281f306440c98b8481ef106465b40f395b6048c08840eb8fce2b845c18afb0c4103a62b6884715dd039665482f681bb03441d140cb8d6e1fb438b8c948187214c4ae40c185fa0c0c20040b39a1602ca05ecae308be28541a483470f6d02de5ef82c2816733dc3dd8b46815729a435b8bde814726bc29c8a5110da2e0c24588af04a9027e20c8c4c8137211452d8564812f29442b2409189c6317a046cc4315b5022e2a881fa80fb0eb4642407995c60cf42534075858e34da038c7b301f9001e0038ae280af239c46d404b85f635a2024c9c9037101061df84dd062500ee3f78c94806f29446098618806b2a6401a40319dce21941db835b0119008e47f8b0080430bbc12a401d9e361ab200cc4b7190d001e2718021004600645f280c5103200ec018801d09aa23fc00383d900922a2468382a1120e0ff41a383490082107401b866104b614fc4cf887714a2058c02b84171149012600c8023018a206412b8021174a0994139827104d609e400e85ab006200ec47f89c3000e121c47b8b2b08d21a5442b8967084210b42158507025e27941dd8b7f07aa0ccc43b8a511336278c4a180491606105a020c1590f6a0fe455640218312061401183d91872008c0c2818907b2008420e8d06804306140c4841d0032008c0628819049e095c59b81711a8e00ec00e85ab0062270c595885711fe07742348aa9031a1354003848710ee29441a98041004210644bb867f195a1d043768531047212440d881d316922c9440a8a9906d101061ec83ab059a0e6c1df83bb13ca10a42608abf0656348201fc3cd011100ee0118ae107b230aa011c007041200fc03a8019007e094450c80310082012c4cd88ff000e082c01d8877003a16ac3a289c3090e03141718a6f06a22f6445e82b10a460a94038802315122c4c20f835d0d2a15dc580407585c61072038ca1b0772049c0968be8809309e42d58b2b1552008c5498a1b0d1900fe01880410096007426a8007007616ac01f83d9093a33841048a51133621dc3a28487018a1ac420e803700b2096c29f8ceb13c62294134848b106e25dc11c87f70d1e0d442bb403f803a00c43a280190082001c01d88770096294426a83d9007e266c47f85ab1386031435885ad00921a2458984af0ece25e42598071152a24fc24589fd04a901c602b824306a209cc03889e5174615dc5458254809300640628031007601040258203003a13541ec8a5111fe21dc3a289c3155211a40248019152a1fdc03c4049809209243fb8977032e10645028315004101c604f83bb1685015e52889790fee24fc12a8a91004220dc18a403f933623fc4e1803e80972b840258493000d014668786931765012e570833d15c212dc018801d17c6294410185ab0e8a1ad4407892f1a1e26f4349846114a9012613c85ab1386352c0118bb5152626f450d804a80830824003820b0cc20d1c165403f896e2c4c2348aa9124e24944948bb703c900ee1058b8b0002062445e801d040616ac10487450062001c358841d0a460a94165892d15c221dc52888ff09aa266c546859d028a22944a18b0112c608e43cc89770cfe02ac34787e90fe21b6405b878d0d5e205434481f70afd00c6003801911562b8406284e3090e007401f8819049e00c42898ba504e616ac01d834b0a5601046a788f710ae1a5428384208077001c00c88ab15c21dec7388e5b1b06351427180c5007e20641288cf7055a02ec01885131ad22dd41c583731a62320c07c8d4d0e4220342938863174a09cc13c824f04ae00744e48e9b1dee258401d801909c60314018803f174a09cc40c824f04ae001c24380c1059a0eac606843507260fb40ac831d13ca109201dce0b18ea22e406383cb00763b9c1ec856b0e26119c78980890d5a3c6c1708457181a2afc5a8403b84a229442d587f7139200ec0384031807e006427180c51032094400381850312107429583ab14a222ac57087f710da06340108479003a27242d580410062))) (q (q (ReplayFast.packedGroup 6 0x1b401884e515c226bc2ca87e301d60734056847f027221b46618a0714e903965708595135e24ec07289fb06e213f40b4840b07f9036601884e501b20f6461540d9806201b43e587db15c226bc3f185950c3e200c06c834b12e2143c580883702b10366018806d0f961f6c2728ae1135e1f043f185950c3e036425f84a681cb2b8420c89af0b2a250412a81bb1a81036657089af0b2a1cfc06c89fb04aa06740b487cf0f1e0d2c2b940d995c226bc2ca83f1175230ba05fca310d01026e2c785a30c3a067465b407b9a2a0f1c5348d2680db01ec036803109ca309c5708a6d017a2b6a03dc07b00da00c427283df013602fc25b8907134214e43f781ab142628c451780a70be214ec0f089890bae261c2dc8238817f01ec04d802f15c1026e0368d831c1631bc163807b19ee0c8c37883c906d635a45ba857d006213946138ae1013629b406c81e315b617dc68587bb0d2e2c343908c271cb60d3473288611dce149c74d8c2715c21fbc2728ad5015614144328c0f0df2031c05f409b81362b8203dc06d184e01b460e80e500f605fc01884e5048e1fdc43b8ae111d623fc2ca89a1153a2a645108a31142611741ef824d04a6043c4ca8030821f189431189bf0dc6043c25384a5120e0e2426082c308aa1a442378d390e1e09fc53d871e81cb01b401884e51402307203dc06d02fe360c01884e51c1631bc1638e9b183a31746bd8d4500ea02ec03d897d12461c845ba8e130afa1fe46b78c2715c2396c63a82b90ef63b9c0f188650df20d347328c0f018e02fe61382b91dce2b843bd856b08ce39c473c8bcf1dda11dc55e8761007d01b60d7806d005e2b8401884e503b101b60d78a591d36360c7058c6f058e33dc19186f107920dac3f7886d1e3600c427283d918562b8472d8e71135e1dec5368d3f00da32140fc80bf10da06bc0e98a59006213941ec8c2b15c234fc03681f914da32143bd8e711cb63b9c74d8d831c1631bc1638cf706461bc41e4836b14a214e43f787591e36049c6bd81871c3e35140c68d5b08a2217c6a6853b16ea356439085270d422184355834d10c6061205fcd0b0f762b5435081cd1a8a02fc19b85991ab235a419c8cdb1c2631d43c882a91cce2094413857d0ff222e442d80e4830b0c2437c818483a72b6c5368ae1006213941ec8c2a836314e43f785ff036106be01884e503b200c40d78ae1132a24ca0d7cd831c16307401884e516a6356463782c70f4e0f9c1b580d1131609c403a86f119f22dd42be8f1b07b206bc6158ee715c21dec0e941d9896e0cf425341a59c162b8472d82b90ef631d477384da82df05bc0d241cd95c20f6426387251ae105161d28253057d043e6278b1f106e104202ec5a30f362f02018c4e310da00c427b8c2715c2200c4d7859507be01740a288fc80bb13dc02e81e7006213dc6138ae1100626bc2ca83df0fc620140e684f700ba043c01841cd839a14d41ab861d0d8a07620f3cc2715c226bc2ca83df098e1c941fe893b16ba23942a58a6914e9076634985f2839b2b8420c807907f6350420481bb897e30ba0a2c4c70e4a12941fe8c4f1802329a087cc2715c21d3c39f8803135e165415c83df0fc6043c22e874902de0ba420e84a3097e123c5d781d90916130c2198a0b0c5a11fc53a407995c216544d7893b11fa10243a78b01106e0ca2018c4e309ee00c46138ae101b229b456d85f700ba0ae43bd8e1f0eb2360c7058c6f058e33dc19186f107920dac42f8e5b0a4e342c34b87bb161a1dcc5ba88610ad639c445c80bd0e420d347328e7910ca3b9c1ad83b708ce3bdc3898f13005e00fc74d8878805f1fbc29c89a1035616540dd802e806300c46138e5b00ba387c3ac8d8318de0b1c2708c1d140201d40bf8c5d1112217c2938ae10ef6351405d89231a9a283439088b1035e0d347328c0f048e35641ef886d0ad639c473c877b10ca3b9c1ad83b708ce1e9c3fb8d45135e165477b87131e2600fc3b08eed179e0dfc74d8825028a1114642830900f204d425f81a880f326bc63784d71936326433f83e08063138c01884b700f100c6570803118e62b6c53640319cb639c4271805d1b061d6470f8e0b18de0b1c6ac87a707ce0dac42f8527183a03444c5827100ea1bc46b48b7510c22b843bd88b91cb63c6c0d78d831a8a3534390834d1cca39e401841af87b2138c61582b8834b2f5c138898a80f731bc6a6807b140201d209dc137172a1b3448e410f8a72029c5288131047103ae26383d9054e0ff440187e3135e16543928543106e30443b48ca70eca315c112853516b6173c5c781af15b609841e0810f1871017602e81a501d6138c40187e3135e16542fe84c707b20ff42528725189e20dc6088c57194e1d9429a8b5b0c3e11fc0d7861d15b61f5c3e48b8f02760f040d1823d0e2101760e681a514da1fbc075859519d224cc2e78adb0782138c1368539135e222c2fe84c707b2017439283fd000a2b0c52888ca839b06940758c7315b629b2093c4e314da2b6c49985cf024e1ae46bd40eb834a24cc07581a50bae174c0178cef01d6270427181a5126603ac0d285d70ba600bc07585cd15b6173c0d281cd131609c447f81e6805f029c29c8a51005d079e1ec877b1ab231bc16387a707ce382c6c1836b00ea1bc46b48b750afa321478d89af0b2a30ac7388e5b1276149c6a28d4d0e42) (ReplayFast.packedGroup 6 0x10e1528c88807700bc3ac8e1f1b06382c63782c700622b8c6a2812506d6217c10180bb1ad22dd460d8cd5168221b40408ee7007633dc528832313aa384c1a68335014e00c43a287ef175e294443685390216010c4d7846d012e29fc53d855f0cae245c5778a870135010e0188ae30e8a00ec3f782031c1600bc70f8d8318de0b1c6a280bb1ad22dd460d8cf7064627541a68e13066a1d64092836b10be335405687c510ca2ebc25f80811dce2d045708e5d067a39945f1818f06b601b474d80c70085029e2458cc30292397474d816b1cca1be40c780c700861f14557407b95321472021cef70ad6224c3898e71008501b601d8b95032e242c2d180ad007629443f78539134226fc5ca81970a12030a01dc06d014e122c01d406d805e360c0188ae3040631bc1638d45017635a45ba8ae1014e020443687591c3e382c092836b10be08241058b41067a02bc78d80bf1d3619f45fb855300f63214036882c817f00bc0538396815f0f7c436845d02fe228c22a829114d63292053c0310e8a2b8c10180bf0f3616446428adb135e039c35080ad0f8a020401787591c3e360c7058c6f058e3514092836b10be02ec6b48b75183608241058b4101a201b4709834d066a029c3cd859115b626bc05683df08ba05fc451845500660a9405780d1096e0cf4418816517c627e2057c48f160212fc1a58be300b9029e78d80a700622b8c1018745015d029e065802f0eb2387c6c18e0b18de0b1c0188ae31a8a04941b5885f040602ec6b48b7518363354432879b0b22321456d8965135e163c773886d0f4e35645a08c311dee12fc1ec80a7088a0c2426b81a90931032e74d882c817f00c457182030e8a2b8425b833d17c60172040c02f149221b4040803115c6080c15c8745015d02066898b6f01022aba057c4b7067a2f8c02e40a590da2aea036c86d15c602fa01dc86d025d00de2cf806c805f00c40178b4115c500be01b859500621d14571803b04062eec104820b14da2b6c3f78ce90a7226bc0178a51014a31ec49d80cb0566295435b8c3300ba196453f8a7b150e03a201dcae300622d0401d407f93762cb201dc03b15c600dc3f18595135e00c411b822d0406082435888fd00fe172c56386d315b60d2c20e83c100c214e4420407f806e24ca01dc0310076080c571403b81b200dc57180af0076360c7058d5918de0b1c3d383e706d600c46a280bb1ad22dd42be8e5b0a4e3a6c1048b4106ea02c42ca807f006e29b203fcc8500fe39c4087403b80621ac45a080370b2a26bc01d833d15b616ac40789450a8e157463840af806e036405780ad15bd036606c8e9b1b06382c6ac8c6f058e1e9c1f3836b006e16544d7803115c60dd45a082091a8a02ec6b48b750afa041472d8527022200dc536411195b6321463d8e71127601fc087cef70ad6043c78d81a480ff1d1463789d50f762eec03f4105806203645718b410076307206cc037006226bc3a288ff0b2a046c018803715c621dc088874501b20dd45fb81048237143c29c89330fde2944098886f1901041625b83d915b608245a089af0d620f6c0a2833d01e6046c08287c3151e0332088cae3168223fc2ca89af0e8a16ac40789c3125e0ad420c8a8900da0a9c4a0410f85be03aa06dc5390fde294435b80da81b316544d78a81119e25a41aa40a78ad6399c607835b11260cfc19783310d5a3c4c38983b71ce239e201bc03700622d04571403795c6307401b8ae10062270401d407f8d4203d201dc6b1022100de03f8ae100622b8c101820b041200dc0188ae30412082c57080d9014a307201bc10f0d6e00ec38d87ef0a72032c05380310e8a268443b81bf035607142f88c810b1e07045d781d10c3a08440c180370cb2299c54c8aee821f029460e40d995c6307406c810f0061046e1ec84b7041606341608763003e14e40a585c314a634f4066410f87b22b8425b88771342082c19e86b101a205141ed80f305821d8c0308ba115060a9c25784c5157e1eac4f282bb08ca101c17f819f0666125206cc03115c62e54104820b15c21ac4524810e81ab04dc09340bf94a21eec0188c6f13aa14e43f786b70bfe079407a40a58402044203fc15900622b8c1058b4115c2046c0ac80a715c62b8425b85ab00fe029c3f78b950b9a03640e180bf014a0b9203fc33d17c6062c52885390062082410582df168208c406a825b00fe140c1b289cb0b12337c11c81cf0309046e56d811b172a065c00087b700622d0408d8b951342029c66f82a502d21fbc0188b41023621dc4d084b707be14e4104820b05be06341188bd7003e071435b826909d1065e05387ef1902070a0c6c3431259062e1ed8ae0830b07244a8416994b62fcc3f785390062082410582df16821d145198a25146205a408d8adb032e2fc44da89ab0a06173c06a8001037216243138289177623044bf842282d326845ca81b482b32b8c018820904160b7c5a080ea821f268409b810f04b614e40c5410f87a208c400085fb021e013a093c6070c05043e152869c81d711741eb8b3c80e31ecc3f789bf10d62e54562848b194a159c5bb8853097608e403881a70d3103662e689df134221dc0d8403180622b8a036c58f0c8a268a018c06d01b200c41ec88fd0fc613946158ae10b2a26bc40184c70e4a12941fe8c4f180206f206cc0d901d60cf427740eb81b2)) (q (ReplayFast.packedGroup 6 0x26fc3d9806b05861e5420885c50efe061c56440539b063a6c0c384db0166014a034c56b1dee3a6c1a38349018e02243898d5f00d101ae3f786990a9604e430f867b059e3202029cca10d3d011e00b8d8318de0b1c6a280bb003627344918b7512fa353467b8ae315c22c8c1ec856b1dce1eec35b87ef01a229a42ca8e5b005e04d433f867b008e1fbc5708595133e2e543d98ac309fa08e40ef854b059d011e01e880d0a4e00e478d85f705ae02ac27e84190d8e22641a38349054a2d8a01ecd831a8a1c840af84510d2e061c685403995c21dec72d8ef7005e3a6c73884db116231e44d888d7041d006e5718ae116460f642b58ee7002e03446c1877b18de0b1c6a281250176396c77b802f18ee11ac6b48b7506e600f425f801b069623fc39684af094e3a6c73883c1077a082c104810516e6387c25889d5073203ec29383a909b63c6c0bf80970ff9006e57080171646360c63782c71a8a02ec0688ae318ee35a45ba812506e600f425f80390b2a1fbc3a287950036267c01787450f2a12fc23583d915c201ac05584190fb20a94287852480372b8c1ec802f0412082c2b58ee715c21dec72d8ef71d36006c082806b16e639c425889d50156149c45884db1e3605fc37382a5014500e601e84bf18de0b1c6a280bb15c2005c0688ae318ee35a40928d8316ea0dcc1ec86b70ef6396c77b802f1316241c13c8271129601d456482c31a9a26fc39082f3007100f65718ae107b21adc3f7801701a229a42ca802f026a19ec36b803d069623fc48183fb0e5a17a412d855113960f0446888570cda0b04371816f0e1500f63f78ae10b2a04d433f803d15c22b8c017801b10da26bc557820e807b1fbc5708595026a19fc00b80d10d6e262c13c82711296027a01cce711d362b84540846b07b215ac77384bf1cb6262c1fe84a704ce09dc260809b068e0d24458876309b6091c78d825305ae2bc45e1846e8037011c160829b0a45005e5348ae115c600bc39f863301a224ac1ec80c3002e0d2c3968ccf19621a244e5805d1a4d005e57080c3097e2b8c5918633002e080c03c8ae3041600bc1048b73045a08d41ec80d10b2a333c1e08c79093a0d1c20e80e100a6053c01c853d060215643e1829e802f2b840178ae3018629ec53f84bf07b224ac3f1873f0d962014068859507fa129c48384c706920d1c02e8017005e00c440286cb07820b34070803d01ea02c400d854b0ae208f201eca6912960b0c4dd88cd01d1005e00b8f1b05ae045c3db894b0dce106416182a50201005e570892b15c62c8c1ec80c307fa131c39f84bf120e01746a28c6f01b227346a682c70176248c5068d590c66129c1a484c1098a00bc7388cf714f629fc2b58ee700621b2c40280d11d3629a43bd87a71cb63bdc05f80cb1936326404086a1007a04ac00b885107e60a04508410595c600bc63789cd00d601d203cc86d155e01e2080c9cb01c21f6207ac419050e350c65b40e98ada1c2a06ccae1005e030c25f8ae31646201406c820300d61b2c4a5807881b32b840178ae31256030c25f873f0d96201425380d9019501ae23583d9040e0364160881300d619b206cc20716521072065cae307b2252c07240c395c224ac01887e30e7e1b2c3a785950f5a1da410a879d0f2e17a404583fb0472030c065816118b22b843a787e30b2a08542f4808b0472214c1fd873f0ed2325c49586cb0c6620140688a69005e1b7c36b86dd01b22b84571802f02ae0b5c05782f501c21ddc0bb40d9947e03640e88d7318f103664298a6915c228fc1e781d10fb61f5431387b90831032e4af89bb1352197a061cae10b2a103c579409b88d631e404d80470752065420e40bf858e02ec1918923024a0dcc6a68d610962149c26d88b10df61aac642886d009100c654f8030815f2b842ca80ab0341029e1fd8b8f0b1501fe3f7807e81370b341cf810081131edc10240818d6e1fbc64d8c990ef21994331816105e100ee3f7803a80ff1c6429983e480771b0c0cc4031938e05ca017c02f0062080c571402f807623f4017808100762b8440180310e8a2b845e9886d0e9e16544d787e314d22abc03c83fb120210240b680e7107e1e5c6528afd138e01fa040cae300622d045718031005e00ec19e88fd10da2abc25b8745183a034453483d9162601746528255078e17fa036c86d11c6297c53a403b807601b43f78ad480db00ec0188745005e2b8c101895b010215ac4078c85183a09d43ac8e1f1b06382c63782c71a8a04941b5885f017635a45ba8c1b19aa1e9c6ac820904162d045fb8089005e00c4571803b12b61ffc4088a6910da1d1438187ef143a29d4470806d0b2a17bc0de406d80621d140178ae31682080c10582090076256c0408d771e36203c6428723183a09d43ac8e1f1b06382c63782c71a8a04941b5885f017635a45ba8ae1096e1afc07a89d5105a3a6c036408980ea2754709834d066a02242ca8bba81130f6477b8ee71b062b8472e833d096e05140b58e65095e1afc738818f1cf2135c1ad8309112611144128ca90e263c4c01f80890ec21ab47768f1b06fe228c22e817f15ca2bc404bca8308dd02063ff88110d2229a4436879915ee292453e8a790a3a29d445486f313e21d5a036c3d902e21e643f78a51177619fc34d805f0ed6165c1528ae1097e033419e82a706be13141c08c350a99) (ReplayFast.packedGroup 6 0x35145048cdb10c222e40638713012e0a0c198809b154e2f3c73c89ff156e30246c18085846a341c042412f88620552095c05d1a46058a093cae304061a0a092cae10b262594318411980ba1f4a083cae10f36041c0b1411595c2045407d8c510201041656d891f020a154c4c98d00822f1e6c0c0828e822b2b1408c8ac8816f355c53489cb016d04466858cf7191e0ab43dd8d111a8a316a031c55700c50226270808880432b3401041058cd22b6a02dc05b13f503fe4288b1081ab203c3c3852080ff1a145708a5b133621140828b0080d716c4035405382f2044201fca69178e2e3409f403b8d6e292c03f87ef172a00fc004803b1a32035420680530c1e185438d871704aa27ec08a40fb937e27e2055c0070aa629a44ed89c51102076c632880f15c61adc055852111e631044fd83d910a62c6c07f8d3b0b6a161c0ce86d50db61b6442781350eda13b43c181171a4501164078009006a1adc534855318822f7c08e80fb08e223ec56083710ca20112091ca51177a04060808ae080fb29a403e411b819221ca08cc2791a8d045e487846880bf02ac5348ae1006a002435b811d137e23fc08b82791a8e017c161825515121e041fe87ae80bf1ffc35b805f05e21dfc3c08a451971045e570811d137e23fc5dc82c304aa2a24542859307fa13f43b389990f0621a2011c02315c1044609481470d2a06dc38e870e821f252458040eb89c203ac08c87a881eb2b8c101857881bb15d407a409595c60f4425b804717c60372033cadb169223742d7809500ce07bc034410b939e360c6048d451411041629b86ea8203266c59f404b9b062dd46a2804a81f7203c56440438b86010a057c893015d010e3ec80430ee102ee77388ed0ad602ea03ec07d139d03d64ad824081e72b8c4c5854505160d1410c8b5e81d3273c6858cf70f76323c49840e187ea10a206ec74500b900fe3fa803e813f1d741d74019813e1d72009c0130412006206bc2d901ad0366384877481a32adc06840d58d0a0ada068c9ff1cf22f3c065cee7018712d42698081065e0cc42b5801c815f31d405740c187b20ff2051ca6917d501d660d8ab7163a01dc03a86f91cba224c3bd80ae80eb27fc03a818f014500fe53e803e803714cc29687ef15c204dc20683fb0035026e787809a80a32b6c40789c3096e0f6463f80c112b60cf41538be300a233b2060cadb101e16ac25382a10682343c348851080eb39c403a40bf9a8a248a051c6f9014502ce37c80b28147224c05140bd9836318445c835b112602041978331003a1c4c06383b71d3639e455089ff1b060c3a05dcc61016502460488c611172031c1e58a3d13fe39e45e78c17112e020419783310ad6007200bc017183902ce44980af9172028e04080c7065e1c4c00e8330810b1cfc0424041890609bc020409f939e35ac4ac409b9e2a0f3204bcf1306750076789801c812338543fc40819e360cfa03ccf1b105101de66a83ea80eb216c1f54071961a1dca034c2790396048a029c88701a9006600c8ae2808f054c571403f9532011a007c8050dc50036007800c80132a740044035949e00d2017c97d096100265338008802f005c571803f005e03740178ae3002e01d403483d9007e31fc02987450d6e12dc19e8be300ba01c2029c01715c6014c1ec803f00ea00bc03489c117ee082410582a3096e03341d983d9067a0a9c5b984c5082603cc0f889e50ec62a0a03ac017007e2b8c1ec8c2a80d726fc1888cd304aa214c208805c80a72b8c029802f002e04ec034c20904162dcc0484053802e00fc571833d096e129a023c9a5148e18f201fc4e315c500f647f8b64807327d44f48a3a80372b8420c8a81157216fc1b8401795c6138c570877b18de0b1c6a280bb0f4e396c5718ef7005e005c6c180d116461eec773856b07b2006c67b89cd124625f45ba8039069623fc3968e9b1ce20f0470f84b10a4e218c37c8893007a22c445c84db018e3c6c38980771e2600fc3b08eed00d62f3a01ccae315c20f643f78595005e011c3a2820b04121e5401c8f1b08b60b546ba80ab083201a44cf8b95137e1ecc02987d880d32b843bd8e5b002e360c63782c71a8a02ec00d89cd12462dd44be8ae3008e275440685270f4e080c6ac80391e362c8c017845b07b2082410582d51aea02cc1848e150d3e219405585950fde1d143ca856b1dce034477b8e9b0df239c444988b900d21b1c14880af0d120b0a035ce791cca181418480b31ab2080c05e403d9a8a35344ea803c8073396c00b8d8318de0b1c6a280bb003627344918b7512fa2b8c02389d5101a149c57085950fde1d143ca8b230d6e29a401c899f172a26fc3d9806b08321f64029c795023a023c4fd85bb14e21db201ccae307b215ac7738ae10ef6396c77b802f1d3600e473884bf09b622c463c80c10999011e00b8d8318de0b1c6a280bb003627344918b7512fa35345718ae116460f642b58ee70d6e1fbc068877b0f4e165472d8ef7005e011c25f83fd094e241c2638e711ab21c84406852710c6014c78d85f7015602cc1848e150d3e22e41ad889300d226fc3d982c30f2a2b24208877f0b89014e72d80171b0631bc1638d450176006c4e6892316ea25f46a68ae315c22c8c1ec804707fa131c390880d0a4e356425f8e71120e129c2b58ee70d6e1fbc534877b0f4e165477b8053133e)))) (q (q (q (ReplayFast.packedGroup 6 0x9541b8876700ba29ec53f8a870d12107437b85570e1a15b40f489bb1039021670f8e0b09ee1d6405e406f800e1adc5348bdf15c210645258a810ece0954428806310da05d4077865c80c7047406283ab18520e4c1a58062808b00ec07f8e5b15c2001c35b8a6917be1f1473887a715c63bdc70f8d0b19ee0ab469b809f0eba03140228ee707b215ac02f8e9b00de001c0628ae301fe01141ec805f1d363b9c01d8ae11ce21adc5348bdf1a1633dc1568d370eba1c9405f809115b63214436808a80df35a40378e0b10da13dc3ac88590156217c1a58c0701aa32140888cdb017901be1ec80070d6e29a45ef8419018a0eac61483930696272c4b0808f0b7a255c4fd825510a62a242c983fd02720a3a031c9cb12c1011606280131aa6001c35b8a6917be03fc5708419008900ee00386b714d22f7c07f8ae108321f1457180131dee031401d82d705ce0ba41608a511aa601147738085000e03fc35b8a6917be2b8401d80c505ce2b8c17482c1089221c41f484c700de1c9409783fd0122058c12a8d270cfa00144e58062810b330c2b58007018a0fa435b8a6917be045474d8e5b15c239c46a2813a808b2b8435b8137150220f40828af880772b8c07f8e5b15c2001c35b8a6917be1f1473880131dee031405280450e8a08246a281451dce15ac05b874507d21adc5348bdf083203d407d811d11fe340c0428a8913f6095442b849b083a09a42c980cf0b86047c214850b087e09e4203803b181502de74d8131000e1adc5348bdf15c203146148435027e21541a5825506e2155c05b87670e1a2a1c5428a7f0ada07a44368a74826304ec4368a510e6e0e34693404580262b8c07f80a507d2001c35b8a6917be2b8420c80c502623b9c02f814907d2001c35b8a6917be1064062804518520d2c05b89610b7a2a2412a885307fa04e43b3414990da29440a489cb173e2d941c983b10e721dc439b84bf120e2db20a4c007018a2b8c07f83e900be3a6c2b58e5b15c21adc5348bdf0f8a39c477b8d271a8a04ea0a2c0070d6e29a45ef8ae1083204dc5258a81107a1d9c12a8851027e21b40ba80ef047104fe08e80c5008a112c614413b9c3e342c67b82ad1a6e1d746b4809f1c1621643ac885f180e1be44498d590f4e1eec5048cdb10c222e40638713012e0a0c198809b154e2f3c73c89ff156e1bec5598d67191d04e63c1878116121042098c0c51aa6001c35b8a6917be2b8420c8137150220f457c810582ea274a052c3e915c2001c35b8a6917be031410184c701821c940488adb042e1cfc02f876704aa25844e580450bf226dc05240ff874e2b8c19e85c9000e1adc5348bdf026203fc3a284b717c6017469240ff95c60f6461540f594d22b6c4ed810480df2b8c1f4820301ea2b8439284c707fa29a409a8ada808b272c4df8d5680771fdc3f08242802721b40378ae30076004c72d80070d6e29a45ef87c51ce21e9c77b8d0b19ee0ab469b809f0eba1eec06280251d360114773856b017e02ac1a580d515b63214647808b1ab203a466d83730962301c37c889301020cbc198801d0e26031c45c88b10df63514559408b991e15ac72d84190f8a1e9c77b809f0f76080c263826d018235146a38c5b19b60dcc2588c070df2224c040832f0662007438980c7117222c46048d830e7e325c5d7808b11321d3c33d8255106608e206ac0070d6e29a45ef880f0aa62724143806511e634a447d8a87150a1e0c23680210fe229fc3d740ab9a1633dc1568d370eba02fc2b583d91dee027c3dd80291ab235145048cdb06e612c460386f9112602041978331003a1c4c06388b910c222c41d58c090df617246c18ab3191e32142e589128123154c06a8286808b2c8c01d402984061142012c00714d20f6435b8bdf018a011408e8adb06e204840428347070a017c11482c1004a0bb2009c0070d6e29a45ef80c5074e0cf409885c907b202145cb802900260254692408581f6047468e868904aa045c1b8403b800e1adc5348bdf0f8a39c43d38ae300de3bdc70f8d0b19ee0ab469b809f0eba1eec5708e5d074e0cf40988d450b920f646ac8d691412336c1b984b1180e02ac6428c8f15661bec45888b900762b8c57083d9067a021400386b714d22f7c0378ae315c204c443683d9074e0cf42e48c2b054e1d14544805d14a20954427898d01fd02161648c2a8077382c3ac8085156e360c4ff83091cf211141db882507960dfc065803b1d360242055ce5d000e342c67b82ad1a6e1d7457081311ad2027c3d38d451ab2282466d83730962301c1ec83a7067a172470f86b701563a6c09c8ae10156001c4368c4b10a60e9c19e85c9101e1adc534855311e6276c09883d90592035c683805d0e86199a09cce0b10c21d6445c80c7079602146c18c09156e27fc73c8bcf17e6032a09ac163009104c61ec8c7e824f20142f688c480df001c35b8a69032606440938bdf0f4e342c67b82ad1a6e1d746b48d59018a2b8c20e886d08a6113c77b8e1f013e39c414887c500de06440c98ae3083a114c14880070d6e29a40938bdf018a113c21a813114d20254692413195c2017c08e80fb06e21d1412a8689022d01be7058a510eb2349c42c885f00de001c35b8a6917be10740988127012904c657081230d1203ea037ce9b174e0e445708e5b136e1ce420c8c0700de3b9c2b586f91126) (ReplayFast.packedGroup 6 0xd657183d90056001c3ff80c515c609e40098acb01ea046c064800f04121d646ac807d1b061e9c685875d19f22dd470f89d51956223c258886d001239c453480351c162adc58e8077008a00ac00980c504f22b2c571800701ea046c064800f0e8a09442ba817d101e21b44df803f14d212dc4488b1300ba0c4412a89fb178216bc2d4803d14d200e45a588cf0cba265430a85510b6901165708e5b0ef627fc45c8e79076e0f2c2b5804515c2266c5a5815100f60a32022cee708ce02041978331003a3bdc389403d853a12dc066808304ba131415d8413126a0e1c45f4035937e21b453480130cda0a6c182885700ad00ae5718013018a080c28d8b69083a131c5af402995b6202c046402590da29a4317867c8027036c3d38e710026001c6858cf7055a34dc04f875d0f763bdc01a803d15c2396c571877b004a3a6c5288bbd0ad602fc0158adb190a30846478e0b10b200a435b8bf280533b9c0228adb07820f6457080c5040600a405c8d55039a0d242e183b117320802022cd5901d2336c2be8c070df2224c040832f0662007438980c7117231d437d8d45156500ae0038d0b19ee0ab469b875d017e00f45708ae307b215ac52880251d361dec72d80351dee1e9c7388013013e1adc06285ab00563b9c022834b120214ac01483ab1a8a35647058a0910b2336c2be8c070df2224c040832f0662007438980c7117231d46048d830e7e03c422180a6808b00f45708a51008a35945704045997a2952015c6b717e5009601e8ae115c623fc5288bbd0246266c20c8b7d022624ec04280251b061cfc5508409024d009600386b70026002401e8ae114a2048c53d88ff177a266c5808d0b19ee0ab469b875d00fe02fc04f87a715c602146ac8b7d0832044c4a0893b06e200ac64280e919b60dcc6478adb054a148c1ec8ee70ef6396c01a8ef71ce20314604880d180e0114705805f004a02d416040459a1633dc1568d370eba1eec03887a71262336c570856b0ef6396c7388c0918ea22e41ad889301020cbc198801d0e260edc73c80d906123514559403d8026031401e81b315c500f60098ae3007a2b6c59c86b107b230aa01ecae310ee294400986b7007a26340288c4916721ac4615403d95c60cf452885fd07b212dc58981dd14aa01743a28c2a806b004c06282e114a22ef4571806f15c200d460680a115c601bc01a8ae107d2294400982e1018a16ac022834b120600f423c8bbf0052272c03089011206294454386891a3a1d9c52a883f07860fec07e8693145628b43c58285058901866878b2b0d260fec6098531116a278a022c013018a0b84571806f006a303457083e914a22ef402280a5011e02440448d1f09360d1c1e0860101f201841d88ba1041e038c5be89410a1e09a40454089800e342c67b82ad1a6e1d7400982e100de2b8c01a85ab017e027c3d380c5181a01146ac8c8301d2336c1b98c8f14a22ef4570841901120fa423d82e1018a04dc2d3852b07260d241a389cb0f6e16f44ab8b3510ae2a2407040899dce15ac74d8e5b07d21f1477b8e710f76023c1ba87dd101a35146038ab30df2224c04883470112382c63a88b9018e1c4c04b82830662026c5538bcf1cf203641848d8314d2272430d88530b79029603785ab14a22ef45708419196d028656d83c108822d941d88347041e2c0425f8b7d106e20fc4a0850f06e201141348121011601743aa84110ea6358a048c4790d12083a047ca85150e2a240628a51177a2b8420c86b709420ff41a48347041e1dc43db89ad134e354c2b686150dd101161f482e1018a010410184c7005230b440b8349068e12cc0224035800e29445de8ae10832004c35b80c50012048c4cd88ff006a167425f8a7b16fa0a9441b883f1282143c291837104d2168c0158adb07820484042808b12ae017422687550ea62dc2045c3e9120e1d14160815d00c2170c1068ba30a15021610181cc805700d435b86b509aa194456682390ada2984349802a80df2b8c00982e1018a0e9c0d984eb00a20e9c00982e115c613ac56d85ab101e03140d98a51177a309c15387451512102c0ee89fa80a302844c78050808b1edc00d845715d900ee5348321063a27dc57a401b849e098a009c0070d6e29a45ef87a715c63bdc70f8d0b19ee0ab469b809f0eba39c43e280ff15c2396c20c803b008a004c3a282030b1a08241058d331ab20dcc2588d4516e6301c5048e0b09ee1d6400d8ae114d204dc540883d0ece05d4377401b9dce15ac05e4013800e342c67b82ad1a6e1d74009801b1ad235640628ae301fe00ec534804510e20f6402f8e9b1dce396c35b8bdf0f8a39c43d38ef71c3e027c3dd8d451412336c1b984b1180e1be40378ee7000e031457180ff007629a4022887107b2017c74d86b717be1f147388e5b0f4e2b8420c85a301560d2c65b8a8907fa058a037c25510a2312c6428c8f15661bec65580ba8037001c0628ae301fe00ec534804510e20f6402f8e9b1dce2b8473886b717be342c67b82ad1a6e1d7439280bf01222b6c642808a802703140098d530d6e03fc00d8af8808b00ec07f8e5b000e1adc5348bdf0f8a39c43d38ae31dee342c67b82ad1a6e027c3ae80450e8a080c2c68d331ab20dcc2588d45180e28240378ee70ad602141ec8ae301fe01143a280070d6e29a45ef820304122b8400980c500c6)) (q (ReplayFast.packedGroup 6 0x1e4198832e805711ac026825100a62dca014c00714d2003440286cb15c600445e38013068e0d243b1833d15c20d2c22e8029136e0df45808af1054a00ca014c013000e00343658ae300220cf45348025100a2f1c39f803908ba0fa401780ed068e0d243b18ae1018a009c25f801f07260ba445182c102f6051c67380c0803f0cf45708419068e0d2c53489cb0706258416185bd1a4e27ec544890710ae09a428582c1023e007c2e14027867a0d2c0c4402195c600440068031000e201419e8ae106961b2c5348553155604d44e480491a5201b45428a7f004211b2012c01315c600441a383490ec60cf45708007001a1b2c5348251018a1f1c0168adb110a154c57a869304450046003800d0d962b8c534801304a200445f588fd15b600ac39740119ce203144368007001a1b2c5718a691c3e004c1288d0b00223a6c0148ae11cb61dec012802d1ab21e9c39f880500162f1c20c80351c161d6477b80391dce15ac0138007001a00a4062801304a22b8c4368ae1004a00b439f880507b200dc104820b008900de571800714d2003436580c5002609444368ae1005a20141ec8bc708321cfc68384a700ba12fc6938255078e20fc2ca8630804f351417d8cf910b2217c60386f9112602041978331003a1c4c06388b910c2336c50489cf190a1d3c4e48037004d00e6570883d150222ec01f4035800e29a4436800d0d9600440148ae1100a2f1c018873f0756035c5df8c2905a617242ca803d0fc61d3c5cd84bf192e2bcc3b4885112c230940eb88e91536234a016c6cb14d2080c397824b15b609e42a98af51392312c2238027011a059c429819b0fa21ef459984c7034603043b7402580522b84062886d000e00343658a69045e08d439f8805178e00b45af8a89094e017425f848b004a01246938a630aae272c1e380a9041e16bc2db83fa805f29a456d8cc10c3500b657184c716bd00ae11a84c716bd00a64368007001a2b8c534801304a20e9c2e4802b00521cbc39f8d2700ba2a240ea40298d9629a456d802915ea312c0a085e119ae17740d6855a80570e9c2e48ae3001a29a411a85fd0e7e349c02e8a8916bd00464e0800d8d6e001c685802b0f4e35640058d8315c629a470f801304a20314016834b067a0d241a38e7115c2396c43985450ec62f643bd82790412127c02580dd05d612c460380351dce003470588610eb221b445c835b00223a6c063802f15c600b4738833d15c21dec0038d0b002600ac0628349068e1d8c0258e5b069621cc5ec85450412127c12880dd006a003443088b904f2004474d80c71b061e9c6ac800b05d612c46038ee706b621b407385931dee15ac4498713012e0cbc198801d11462c2c2ab8038805f19f40248557190a166c4e788a313aa0342008cae110da001c557841914d203144cd802f07121f4c00f859504d2010a006c01304f22b845718007018a0eac5b98011001a1654031803911020e4c0818c1c807329a43858ae1178e29d420c837104aa07f40f48771038e357454385ee806b096c570883d15022c844368aaf117500be5348adb13b6154c0ed8bc5138a18bc479813d0c6a059c58d898f0225008e570899b12b6008a016cae307b221b40038aaf0eb200d474d8e711a1600ac3d38d590016360c5718e1f00722b8472d877b005e013c3a282090416256c164802d1a8a382c481890105f60dac67c885f16ea301c43088b9018e0f2c01f8ee7008a030c5e78e7913fe2adc4ea8a51139e32146b28cc2809f00e4570877b1cb600d474d8e71018a001c685802b0f4e35640058d8315c6004c12887a9048a2d7c049804f00720ae2027cee704ba351417d8cf916ea0dcc2588c070df2307466482670872013c77380351d362b843bd8e711cb6360c0158d590f4e001c68582fb19f22dd400583730962301c37c80c50e5a042464289cf1412302445888b9018e119c040832f0662007477b8712809f218445c80c708ce02041978331003a3bdc389404595c229a445182911a4e26f42368689022d00fe5708a69108a2a040278a630aa2237c245870b06e226f409281c7150e2a144d6851c805f2b843bd8e5b0eb200d474d8e711b062b8c0038e1f002603146858279101e003c5658c85059235146b589cf0032382c2c6802f13aa21846038ab7117227fc0638e7907962f3c15c80ca807300ac5718a69074e172401c8c2b0e8a256c69389bd1512075201ccd83005635643d380071a16351417d8cf916ea002c1b984b1074e1724062886d0eb200d474d8e7115c6387c009825104f2203c0078575159632143a28209059205f40858e0b00723b9c2b58ef700e900e6534802b007e00e457b403f94d20254693403d800e00fc53485510c5e34a41b8860f0bea0a5201acae3006a00f447f8ae107b200ac5718a69096e30ac589874512b6046201ecae307b200d4003802b10da26fc01f8ae314d200f401a8007005603d4062886d137e00fc5718a6900261d146918d1d17ca2da4251817d008a00043668410808b08c425b8ae10202058c4cd86910b622d2420885af106e22dc1b6403d8ca600f43e98a890d1207540b1403d8ca626fc02e806a806b001c062886d005626fc01f800901ea2b8c534801304a209e4407800f0aea2b2c08d80c90e8a05f401a88ff131a2b8451a8b4b109e12dc4488a4d1626016c5e085af0079) (ReplayFast.packedGroup 5 0x2743e382dd052d00066c18ae3001a004c12880c5000e342c73880150ef600846ac87a70016003c104820b0d62351417d8d6916ea0dcc000834b067a0d1c20e8e5b0ec62c6458580dd0aea320c2ab89cf1dee2754075856b101a301c0048adb13862b3a004ce9b00120eac0088e0b1dce31d405940098aae0e4c4e58ace800300840038d0b15c6003c6a282fb1ad21e9c6ac800b1b062dd41b9800d0d6200543bd8e710026031400e8ae3001a003c35880191672005401086750416004c58c8b2f05820a5c00080c5133623fc3a28ad3054a16744af8965003e002443b8745101e16ac4e1895b0046043c2a3812d1486293432188c117da2c6a00fcadf04ea1e641ff865315a60a9413c8b8d17a216bc3c68be30b2a313a00ece9b03660b2462a8e5b003e382c6418ee70afa273c6038ef713aa1be4075856b015d006600a8ae3001e008456d880f1386256c01283d9054e204c25f81010a8e2b3a007c021002a39c46c18ae3001a004c12880c50f522f945b4824510f62d7c0be80471cb600640038021001a2b8c0098251018a2da443d801516be003c012867511fe1adc5f2817d008e2a241ec812b15be2b2200cce9b08f214ac00c8c550402021c133800d07820e840498a890d6e004c571825d07b2130454787ab157e119401384250d2a343c33b85af0b460db406f810d061601a40f984948033001c68587a71ab2002c1d58e0b06d62a243bd8adb1906343c4e780191dee1a443498d690ad62dd46a2857d1412301c6048c751172031c1e5889301020cbc198801d0e263b9c52588450b4e0f0c1fd402788ca0abc183849501a607d2012c8ff15122b6c68789c30d221734676402180262b8c12880c504062da443d84c716bd007e571800d0d6204dc0628adb101e16ac4ad801f08f214ac164838f0022272c48183fb1606176a00fc845150223fc2ca882e802b2b8c0068013018a2b841d3833d0366005425b8be3003e082410586b11a6a053456d8d0f0d2a0f641ed80510ec608c46a5846900b22c2c42b8363063e280a00fcae115c612dc19e84a6802b2b8419e80c50406146c63e801501e5004609b85a6801b003401288fd10da001c68580250f4e3564005800d100a1cfc5718011067a2b843bd8e5b1ce21b2c5348e1f178e03b474d80290eb200e40108ef71dce32142b589cf003220e40168ae3000e29a400686cb004a201400883d9178e1cfc009802f01da0d1c1a48763018a0eac0158027072612fc00f402d9c16216442f8c070df2224c01680071a160084642801915c6004400689cf107229a43658805067a0f645e3873f06960c94072402d90c222e40638713003a))) (q (q (ReplayFast.packedGroup 4 0x2b8465a834906960314008800907261ac410080c1043a04a2008cae30006000400788fd067a0d2c0c4400f802609445718003068e0d243b180c50406092c13787c715b6006c19e8ae10016001c00086cb001a131c65a825d07b20b740ad8c0d161627942ab8aad0d2a1c1c5b08a6b16620c6c1d8872b010a1c52001cae307b2003400980c5002214ac1d5800f15c2000400188fd0e7e00645d4801d15c6003c570801907b2002c0038001000600340628011003e16ac36589cb078204cc1fd869300c9007e1c788710d62341c687869312120fea00ecadb1632347c6a08d07097e017400e80b100e50076617825480332b8c1ec800b000e000400188fd001a0314008852b07561cfc0078ae108f200241c786b10946041c25f820f016201ca00ac6cb14d2109c27d40098d96272c1e08adb0b56310401d8b05151203da001cae3001a004c00380010d960024051800d018a004457183d9001e080c26380130012222c23c800b000e000436580850006151c00a838f05ba02642e18ceb155a29ac61f4015801a001c571800107b2004c00484c70d9600ea008c001138100261018adb04da0022007c001018a003457181b31381002e40280008013097456d8b1904a21cbc0bc841d078202e46aa80c51116131c02083d919d608ec02a8473126a) (ReplayFast.packedGroup 3 0x2456d80011382307a002c01315c6000c006800915b62c6420e81290d2a051c677834705820d243b1814306960cf40058001001e1cfc45e8107018a327c1e088fd15c21b2c20c8255000a20fc1ff8b010c2e26b44d3801118da21b425f80c1120e10540338407153e299c520401195c2106430b8770801300040098ae30006001c365800d00222c6420e81290d2a00243954011801600040038009015a02c400a400995c60f64001833d15c2000465a800f0b56111c39f88fd0696002c0068009136e0dec1078b0116fa20dc4a0850f020e2fbc12d87508013002c000800f0e7e2b8c001800711fa0f640068013067a)) (q (ReplayFast.packedGroup 1 0x4c5718003000e002456d800f001a2c6420e81290d2a0004365800b000a17cc3f5833d04c22b8443687e3135e165429a894315f618a2007cae3001a) (ReplayFast.packedGroup 0 0x2e00042718ae28003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a00000a0a00020000000000000a0084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a00000a0a00020000000000000a0084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a0a00020000000000000a0084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 101, 103, 157, 173, 175, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a0a00020000000000000a0084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
