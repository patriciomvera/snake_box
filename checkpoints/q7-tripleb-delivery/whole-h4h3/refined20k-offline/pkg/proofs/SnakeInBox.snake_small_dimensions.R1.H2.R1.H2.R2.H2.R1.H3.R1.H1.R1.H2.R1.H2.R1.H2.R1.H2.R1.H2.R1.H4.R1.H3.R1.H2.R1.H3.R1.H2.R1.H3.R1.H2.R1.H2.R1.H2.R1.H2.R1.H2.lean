import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1151c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b7)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba1540e815)) (.fork (leaf 0x1822c448831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c631461883)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11518f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e434839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x188f0a2ac)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x112a23)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0xd219422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161ed)) (.fork (leaf 0x10e195) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227448821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374668c5)) (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x185703604)) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53897) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1c619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x5702e)) (.fork (leaf 0x10d1a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18c7112ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d18f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e470881)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c23827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x10817b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x184f022aa)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x19226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a23346288d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1578fe)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x14622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xee1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1568fc)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17e27c4d81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b47586b)) (.fork (leaf 0x10f18d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19426845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x110197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c434851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b3)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba16c2a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10218428821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x11218f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238460881)) (.fork (leaf 0x1131a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43a839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1558fa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b9)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15787e)) (leaf 0x1141b9)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1181f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15687c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba15426845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742681d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13623445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xea19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842c821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c470881)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1141a1) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1151dd)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1857032aa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742a84d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4e01c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18bf102ae)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e478881)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1887092ac)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1101f7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10e1ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11218d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e891) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x117197) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c434831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b5)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x420740c815)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x11318f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1c61cc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100651c8a3716fd0ffe57b8aed16fd0fe62d885a487eb2ca457b884d16a10fc62d8859e87d70e2c5e7838c87d32da42a9837687c73e842728fa287c33fa42db8fea87bf3fe40f18ffa87b724c443488668797229c47543a7925e0e9a1dccb2516a10eae57d8b7e874f24b40d741f383e62da21d2c9cf13190e8e47b88f916fd0e8644688e8873b12945e784a6873305ec2a781f4872b13545ea84d6872724c40d742cb85960b140d5437f894212a405284e103650df65b4817b0a9e08aa1adc2d506b50dee0bd84ce86f30f041de81b286ef07b45b4437391d630bc477437195ae2b641c3436f93fe28040d7436d91f623d40da436b953623a21b1c4630b4d0d7e4ce899516fd0d761b2836703550d6e16781aa86a32db42e4809504650d36095812d03650cc648a8919035d0cbe1b0835f03550cb6196842f03560a1c17b432d885e0c7e04280e8863b10bc04480e886370d541a981aa84d7244c135431986460ca40d94313a03640aa11ec23d1ccd0c2e11e8e64861308f47314307847a3982179c23d1cbd05560aa8d7c85db05546bd42c382aa35e2160c1551aed0afe0aa8d74840f081c6b742bd840e35b215dc2071ad50ae61038d68856f081c6b342098412354215ac2091a9d0ace1048d4c856308246a542af8412352214fc00b1a810a6612b8cea850b095c674427d84ae339a13dc25719c909e61118cc8845f08bc65c4277845e32da118c2311955097e1188ca88437326c12f821b191909d612f8c8884e72d8443f427196c21d5a137cb650cad09b65b0864684d7271c4c4426986b606aa133c1bd0d02247c33a423d9cb6000472e422b83d22da2114c11d0046048a10ec1bd126a021403f4219940628140d7402985ee00a417f42099a8a06fc6a342079ac635940bec17d16d1080e6a98bb91aa905566b881c31ae504166988d2f1766341a07ac0f51a35002e0058d2b1a360554005824d04ae34ac0828cdb19d633f40058257044634ac0828d2d1a2634546838cf919d2099c66c415599de2ec467841059a3633445d48cd2801709a4082825719da093466f823d199e08bc65f8155040e082410c821d0406002c8149027189d002e0058c5c8407080c635421d845231d210cc21d1905082610c8c92840f081c6514155845632c2082c257049a088c11782311a02340c6778cf119d6336c66e8cd1199632e46558105043608246458c8d190e31ec0aa8c78820b326c0828c9484d3095c12682231a2e3464683826519fa33ac66e8267999233045d18cc284cb341c6778baf19e1097e12f8c77037631e212fc20918f5095e67081c119c50936111823d1999088e12682570446086c1048c9d193e325c6458c8d190e31ec0a98c7884af08c4656424d845e32ea11ec23d046208ac657423d845e32f2118cca50006329a117ccb3037a32d2115c20704463282103c219040e324210cc21d0432320210ec229043a31ca114c2290456409c8128c4c8457002c62d4229840631a2111c2070436323a103c219040e31fa10cc21d043231c210ec21d044640948118c4a8447002c62c421d8406319a10dc207041231f2103c219040e31ba10cc2190436408c8108c488437002c62b421984063192104c20718da082410c901f203a311210cc00b18a508261018c60840f081c1049021203e311a104c00b18a9081e631820396c6317a005cb5f18a100260048bff001508060048bfd0015078e0048bfb001507660048bf9001507160048bed0015001e0048bc9001500160028b8f000d070e0028b8d000d07060028b8b000d000e0028b89000d00060008b87000506fe0008b85000506f60008b83000506ee0008b81000506d65b28b6116f506ce5b18b5f16f106be5b08b6516ed06ae5af8b6316e906a65a5800a834b2d0400541919552002a0c7c9e1001506364ee800a8317226c0034189912e001a0c3c863000506163bb8006830719cc00141818cde000a0bfc669000d058e333800682bb1994003415b8cc6001a0acc6310005055e317800282ab18ac00141538c52000a0a8c0070c4e00120a7c0070c4600120a6c0070c4200120a3c0030c3a00020a0c0030c36000209fc0030c32000209ec0030c2e000209dc0030c26000209bc60d001104d6303800882531804004411b8bc6002208cc5df0011045e2ec8008822b15a400441138aca0022087c45d0011042e22c80088213115c00441078582001207ec2bf000903ee15e800481f30aec00240f785720012072c2b70009036615a800481a30acc00240cf85620012065c2af000902c613d8000815f09e400040ad84ea0002055c191000902a60c78004814f063400240a583160012051c189000902860c38004813f0614002407d8302001203dc17f000901e60ab800080ef0554000407582a60002039c0b1000901c6057800480df02b4002406d81560012034c0a90009019e053800480cb0294002406381460012030c0a10009017e04f800480bb01f4000405b80f2000202cc0710001015e0368000809301a4002404380ce0012015c065000900a60318004804f0174002402580b60012011c059000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9d2157c5090a020afc15b8d571a660aba280c5011b05142668e850599e6342212fcc8704bd0c4e642825e85330c4c14c850520210a6614c901886270c4c2848505201d142614c9016885710ac7e885091f8d10ae2158fda8a2b14547e785091f8914562158fd88a07140c7e685091f85140e2158fd689ef13dc2868f5e89ef10547b6430b861614347ae430b882a3daa184c3090a1a3d62184c4151ecd0c1e183830909fe3a12184c5111d250c1e74a8e9e85870b0c18384ff1d050c1e2888e9085873a5474e42c185820b0c27f8e808587144474742c19d2a3a6a15dc2bb058213fc73f42c18a223a3215dce951d3108f611e82bb0a56392a15dc5131cb10ae618582b90a56392215cc5131cad0ac618482b10a56391a158c5131ca909ee183827b0a56391213dc5131ca509de13b82c30462356c15d42778a02361a13ac27505820ae41588d5884eb14046c2425f84f613dc281827704be09d428a45fd8eaa2daa2fdc03d01d603a417a8b9f0985057e0df81a102ea057a2fcc001111e219a290c5c70a4113ce00084f289df06fc233816502bd0d961b284ee80ff06f405a809500fd17de0de809900fd125e271849684ff0004144846504fd0ee60de8085069201fa004c00907710f6e00083da87eb00241fa45f587662f541da45f18dbe099a2f5c3b7174e0ec22f2c98b183226422f1cb6b0f7a30343dd41938386138c0b881f702ce064a2d1c5a317d2167a20dc41b024902ce0e080b28bc31f945b645df8fc22db22eec7b916d5176e3db8b6a8bb31ef45b545d78fc62db22eac00710b9172e000886683b307645554201840218122d9c82516dd1686000827e838b07144f14599837e057a2c4c1bd00fd161e0dd802c83df07bc5b445858386064a2b8c1d90ae107ae0f58b6880d7000c0354237846e2db211cc23916d908d611a8b6c847708ec5b6457384022d0a2b7c00916a113ae3da8b6a89cf06f433a42b38012183a13ec4e709d62df2118c2b3046234e46988d2f026508c62b9827d0ade08c46868cf304f613dc281827704be145413a8c85172a321a2b9c27d1a0e342c118856f99de02ec678456d933e1b3c4c542d985b20b7c0d542098ba205ec104456b818603040d5456996d205bc0fb81f28acf096c026811c8acb273c477446f88de06aa1ccc049004e0e622b1c0b9026203aa2b0c0430365145628a8c9887c30f847f7455f87c23fb213ec27d1a49140e2818cc489ef13dc66a455d96da026c12d82328aa32dac343854996d61fbc3dc454794e229dc1d545459d960cac76645439c0a1fcc70345399e3225a478d4535849a114c38c811e81cb0bdc07282f88a5739041268e3e8a53384c70a8e051c0e37e45e38df08a4f3b2c47e8ecc8a4b1f745b640e781d22eb407345218556136228fc17b09ad146e17f8b9305f514665b6823b0466135c0318482853f0de414f44bd937e262214fc34308320e3a142c41d086a0e4c4c541f183e22da213ccad1159a2dfa132c28f09c21292131c5530332148a12bcb3d0c9509361318b6884471e2c3c681ae8413155c25e420796d61ef460f87b884072db43b187ed0fc1055648f891b035d03d60908ba7024d03ce1df83bb16f903164c68c311311002e101851902aa081c1178d6104120a1413c800b0446093412b8d411a5e350c677826501e633bc6978cc1018903ce6648cdd01ea33bc69780f319a103d66758cd919d233fc68980f51a4d09e613c8cf9053e04146874285853e04141428d131a52002c6a145198a02362a101cd9d1b3614641018d8c8a3308bc6ae82bd05da0ad62808d88845f0ad428c827d1a5208bc1428d148a3334fc13e8d231a3634f46988bb51a5d09f61178d111a1e0994118c21b19e908be10d827919f5086e13e85190a3608bc11885150435146e2818cc68a3313dc66b4515992a015464b45139c9a001c72745119d0e0014744450d9eaa114c7a945099f7e14fc7e04505a01608048064299a026002480a428584f233fc14c84f7049a336a13cc2850a0a140c13c450589ee3362281ccc119860222280cd7f16de1e3a27fce7b055a39e2119c23316d913f61c9898889f705c40fb81f089f32da40fd804706ed13de668809d19a507b67628ed91db63b2c7668ebf17be3ada0f4cb6903d201f40f644f5836a07040d944f3854a0b6413f44f1935e26ac5bf44c980020b3426444ef8d021a0c2d8841d05160e1a264c28904fd13163dd8b6a89870d0419b81b284d30d5c13444c1875a03441d944bd8556133a25dc9ef13e206ba25bc2ff005212a425080fd096d12e61a6803901d512de05281b2896b20cc41b803d01d5015602a8b688907138427181b28903120c24081aa89630c6417c44a78b6211ac2d3449d92e225d40da4499931e306c4c8449782ce0e7224ac4e302ce1292248c4e302ce129a247c2a309c2122e26c8bbd09a50fc61a383f0890b26fc4e68b7e88d32cd449986df1311117e5b685990b0e08ca1c9c933072511162a6844488bb2dbc424882488b72eec0f7445993f627e40d744579b723732226c9cf13251116155832087f3118c1fc43ab95e20eaa21dcb6903e62ef41bb442b9fa607647ea44259e320f0c78d441f84b6049a20dcba50241105e7778f00882b3d840e28f62880b3fd420244138fce2db2204cb6f0d9e2cd441243df87be3ffa202c3df1ff9)) (q (ReplayFast.packedGroup 6 0x10a6214843316f91796218841d0bc91e3e3ad86bb03651e2657f89f7159115662ac854f14d91e1e15183bd0bd51e0e43488870b951e0669881331a5d1dfe06e80d7070d1bee37d8b6c809f013c3bd477d965e27b4564477b8062161a022c77718121ab2017c02f008a161a3bcc54f0a45002657d80088d5b2dac3f686ac8eef2dac3f6875109891dd644a8a348ee72da40bd88ef11e201542ac822a830b13ac0c285dc8ee30a9c2d0476f806a161a3b6c48307291dae26784d7054602a40d9472180ea07422d3c5c90b4d023604687208e173e6c323870b0ed30f8c7d4476790d6172a3b0cf951f4d082e6d9820b1b691d7e0b884e307291d762da820084eb3be47868f2284372dac2ed8c1d0bb9041610d810504e90c4e043866a84bf0de40d98087071900fe189803f04bd1d6e04383c107d51d666d981ff1b690f4e78c83d31e351d5e0d9866b006e1af23aac4d317a6135a3a7c09b02391d2e04e85248e930ad417647479bb6378a3a2c12509820d323a1ca030e7d127678c849d1e35002654e80088e830aa4267473f90de172a39ec55916d1137e2df84df09a51cee16e82d703551ce604780b28e6f23ac61688ec8e6b3e441f186411f323ea438547339cd20a5c73547319e8610d47a2470989be1c22397c34d01d51c8e3f587228da32db43f686d08e5b1a040d7472b81121a2407447298552122a393c54b16f91c8e3f88b7e8e4302042c4405180a21a3a38fc36d036a1c7644488f08e33225454d88f08e1b3f242ac8fca8e17185c28683df0c320ad420282ec8e1313745be4707911a21c44f785ca8e0b1fbc0da47018266175237fc68109cd1bf626e854b09ad1bee3f7869d0bad1be633e84e68def14bc13146f58d42139a378cb6d0ba205ec2ae46ef9216241c5bf46b186e61ac234cc69916d902f605e80bf03551bb65b68093046a1bae037806901dd1ba654a8a7114d91b9e43a85f88dcb14cc01e82f6847308dc5dd82388db702f405f847c8da7085c10a82e28da31d8c2f046cd952a1b065398a6c8d7f07dc1a046bd83962edc0e846bb85220ef41c746b981ca19ac0e546b790da220c2e546b5888e02e4208446788ce11940d546b382ee1662358c17b0ba2082447788eb055a156426746af85f22f3417e46ad8ea2176a355c8710b951a6634c87ef0827104c61085d68d3727a434d46a9849a16ca353c293094212a4052829e88b72da422d83768d3721cc2fc446f88da11ba30fc25504ba2df214ac6750cd6021c1f54273852a2a34139861f15211a4614385a08d1f00c405f81970b0d1a3615485a080ef01dc03a859a8d1717342cd8685842e08540d54683806a19a233dc28b0b4119de423882d0b6519d60fb81fb06f119ce12985b28ce30a240d5816508e60854337c1750b3111f623e847b035519b60e38bbf039119ae0fb81fb036519a6149853d05ed199e2d885a68ccb00ec0fd81cc8cc700cc0d185868cc31b5427342e385c20b8c0d5465f93e627d40d7465d911a172a32dc4251e4d03c60788ba101d5195e04380ec86133dd47a483088c9f3c7c799464d89fe3c3a325cef51e1d192677a8f088c2b3b44773427b84f63aea309cea71d75144e7538ec08a23144c28846119c16387a307ce0b1c49183627a8df48c17377c6fa46099bbe37ea15fc2bf1b9906ee0dd8daa8c0f36446d5460583763692301cd911b4914ae29586151e6914ae29586131e4114ae27f86111e1513fe27f860f1ded13fe179860d1dd10bce15d860b1da50aee13d852b1d7909ee27f827b05760bcc73844ff89fe3aa213dc60104f6182471b46018bfe181c71045ff8a021814706450189ea180c6fb44f589ea18046f044f5857e17fc6e744b98002223c47888a310cd0afe15785011b750abe0dd82bf1b4d06ee15b82af1b2500b600d8019017212e2006c00f001a06ec02782cb00590d061a08903121a0cdc27a461f93b62202284caa30eb9141659e87a488572cf4547421b8436187a13ac21b1a3e09d42848d36856f086c15b85051a410f8621583e08c3710ac30d46178c2e186a323cf9f1f5d19167ce8fae8c873e7c7d646419f3a3eb231fcf7d1f1d18f67be8f8c8c773cfc27b46399e2e3cb231bcf171e5518d678a8f2a8c673bbc78146319d923b72317cec91dbd18b61838eb2847b38ac11e462b9c5a08f2314ce031c2d189e7008e168c4b380c70c46239bae37b2005c00b1b8d18860058dc48c3f347c15b421b8c3e086c67b461f99e6343214cd00305310bb68008298857b400c80342b5a002401a117c22f1b5d09de1178dac801708bc0058db0846309dc6ca422f8c3e0ad417682bd046208bc6af461f84ee366230ec2771b2d0a66802829887bf3fdc1ef43e19fce0f8230dcfe507c1157e7f1855e8c333f842af442b9f7a10aa30bcfbb085514567dc85148a1b3edc28a45039f66140a27bcf5109ed0c2e7a7830a882b3d3420a850d1eb5105620a8f688c2b3c74309cf070c233bcc307cee50c1b3b3c305ceb90a5713fc75243079cee0c1a161ce7505850b0673982c08a2339bc15d44ff85e614ac2888e6d09fe39f2288c5111d1514ae74a8e96847b38f411e42b99c760ae2158ce390561144e71a827a85e7182417985131c6614ac72145138a263942304ce1d0c0f3824302cdf30c073774300cdcb0bff36dc280cda3057f0abc6c742b79a6a) (q (ReplayFast.packedGroup 6 0x221a3a9caff15aa1df23a8c18503691cce05d839313111b667918f250a723c1432446bf8f7a232a31fcfa70a2918a649489cb1311151676a85451005189631486251c0a381c6fe8df1178e37ba31dc34b068626222fec99b123a264a295c6d50db2086227bc7530bfa1d4435f81cc882b18ec20a42c189ee1052158c2b1058109de13b8dc0845f08bc6e144158fbe18fa184c7df1f150c1e20a8f1f1e7100fe1848733007e1e6429542c385861ccc1838eb491f70b0c75847e185863aba20ac4150fc10c2e79e830a91970504465489794061c3239cc01f0e7111be16c81ab08de225a473c91d11f5216648b88e6903f20cc40f48378b6e21620b6c16102d9013e05b804e8f7706843dd4045808a2daa373c9e90dcd19de33b8b6e8cf71a04330466385aa198a232c465055219ea28fc5c90a3d1dee026877a8ee311ec3b84735859e11dc3fc46d792561b5a34ac9030986243439a44f3926220da236c46d068a0a2c27946798cf21a5427344c988ca0d5c15484c88d271a4c33c86608d37246c34d46078c3a181a47fc5a1035523ee59a885091f312042d048f79e760c2a2a0c5410401137629b84dd095123d648b88f48ae72b8c2b948f58432239e56b886491cb11c423981aa91c71a0444e48df88921042091c1231732049231ec63b0c791dee05b81970ef5235e15782bf08ae1d646cf48d582462e6c09348d38fc23cdc20a423984722db2468cadf0ae5233e14b85ca867f3b2c19f8ecc919712ec464c8730b95231e7668ecb0675230e7658bdf1d99193e32783089183113c0298124917f1b8436f84588e3b271c38e48bd96762dba45dc9cf133e264a45cc53f14d90dae44a836a916f07445cb81ce8eab138c0b98754916b227c4c448af8d461be20a5c6c90cfa22720a2c709028a052c24148ad81f606ca454cb6d1bde150c43acdf91c1d13562a784d517aa21d23facd070fe913ee27d8b68914b264460a8988914308642e54739869a1ce226bc4cf01b2135a44fc927125606ba44ec92b0d46139a3b8c353050e0b143b8489b820203c244cc03305ed09f6097813104fa0d32294ce150a5237bc6fc44a7868e17342534897854a0d1433d479f923a1e7a448c4770d1922261438300910f267c4c542fb9c0a1f04703421385f62f2c17c42118422084c5be4885812e1622440c0b5016e06aa42ccad710b121fe3ef8f8890f70aac2f5487997960e2a43bc54f099d21d62a784d690db1b8436f81ae90d70a4442e4869823a2eb408f48678862266c1c5486596022b22431c2ad0bd521862e5888d112217aa42fc3b317a20ec242ec38f17420e2242cc29310b906762c68593033a059442c485d885e0e3a42dc8490a4921662cc817716d1215e218898a90ab026c1d948538a66210a428cad71591213e57f8ac8908f000c1e681b2908700f40e444b1859212c241fc177099d20f656b84ea814b0294269483b81ee03ec28d48399126172a41bc9f30d5520be3c181b490572da40f78b9903e11b8e371812d01d920a621786e4904f00e421780ee904b096c115482393ce2bf456448218b6609340f943db91060f6a40fc837006e03aa40bc169039920564188837039505b60b6819d0b31203e0b384e30955202e14381aa900f0484030811c900b1b841c94229900208a426081b290073adc76a8ed70a4e3a8c30946d78dae1bd2400c12b0122048a3ffc0e900ce03aa1b8c29306e11ff6149852d05ed02860e480a103951fee097813116f91fe61a282a90d211fde08381b2877302641dc4435883a10d424c47f58f020ada3f4c2f517b60bf21c2c38517c20e1a3f3c9cf0dba26221f2c43108a60f944c8479b96d205c40fb81ee8e6b070c0da470d852e172a385c70d0e1508c63cc8da116d236343ac82311b5236f2398c70d0e6918ee398863a86131e6c39883088a071c3428144158e62105230ec7990c391446399851085831ccc16045ff8f3200fc2ff8e2485871ccc161462d8e6618b213bc79904ed1f963cc8230837700fc3cc81ba845f1e6411744ff807e1ccc3cc84ff1e110aee3cc8733007e0aea13dc03f0f321ccc13d460d8f3200fc30645018f3200fc28042f3807e1e6439982f31dcd181601f87990c0918063cc803f0c011f8e01f87990bfe387a15fc799007e0afa157c799007e0aba15bc799007e0ada082c799007e041227ac799007e13d46fd46238016188a326c7990e6600fc32646178e1a185a1f0c70d07c1186e386861a8a2b1c3428a450d8e1a143231fc79b0c7d18f63cd863c86171cc418544f78e623d0427b47e18f363de23efc79b1ef51b2e36386cb035d1f7636386cb04311f5e0bc85988fab06ac13487d385520eb23e8c29308320d0c1c347cb82f608ea3e3c5291bb2378a3e0c80d101206d2076c0ef172203b23dfc88f0e7d1ef64918925035d1eee2a7817704551ee63d980f703651ede1a1837907d51ed676583411d991ece1e383cf16f91ec616682d303551ebe20e83ea8e4b34c43928d2e84eb3bc421282748f5b00fc3cc8da1057d1eae192832716f91e964e389928f3f266c4c5479d8e1a3e6c3b486470c3614343cbc3df0c3210143cb462194f229b2005c7990c42002c3ac8d9e801709dc005479b9ede11fc7b847999aa605a46aa470d8e1a2da23cbd00905311e5636b869f09cd04de26784d3026e1c223c8c5c707f1) (ReplayFast.packedGroup 6 0xf341e883c904212b0604b83ac957f309c5364a95952a309a08dc11b0b092aee22b8de4956b1884536853f094128ee51d82229563115c3054237813e08da556cf95080a3e9c281855e9557140c554c55f08092a9e30589d287ff0ffc5644aa39e0a3bfc5514aa59c460ac23fbc3b712ae1fda551cf110c72196c31e88f70c8221fc550cf991f522a7628687968b43026c2b342a5854a168254bc5bb02320eda54ac9e50c412a464ab831887df0fbc17b42ff85fe2e5c17e4a8f8a7e29b2300c6010a210306060809702392a2e3d880c29513279454d8c270c412a1e2a78b68950b21b41354a838aa206d238ec9030e392a0677d8f0d084a3c8a06ec09b04b617340918229025e04c40b389b50941036e04d825b0b9a048c11480dd01b6028253fcb370dba273c52c4a758b5226d40fe8a73849e072a538c6df0d36088a537c0910245198e02680b70cc5298e4f28b3114c529ae4fc87be94d309640904a67842a279a532cad70f1100ce04b81aa801b00cc0064a6395a6213a530c09b10d129764e3849894b3266c4c94a57835e1a86350867a94a3184c30a486f90de20e2527c15708b1293621082f6949738141258e0694932dbc3c2476791061d9a523c35908421ad2522c91d165e262a508c4a9094a16dc5084a43813a1bfa32ec87313de19724ebc8730cb918fe320887f0c7d0f4e12581b2879b0f4c0d98f19079a3c6a2b7c9d70add0bce48982f2947f12144c9463f9f323e147d48f950c7e1e5a423cf191e360f4c423849c947721cc44785ca9473272c4c94a3792461e22519c27b0c2928be4768c0711e128b648181b48b7316a42dc85a493eb109432746198c3210124dac5a90b5a2df248bc5b715ca1282488c5ad03f91fd64da87f491af37244da88d6807f24444da8dc9007d1c2e4fa870a8f3b27d43ce47ad9b9226d43d6473193ea1cc230ac9110c2917fe4da8dc90bfd18ce4888632882f244420b41bb936a06ea27fc911136a372448b84fe84f726d46e4827a8c1b26d46e4860c8a0326d46e485008c0b26d43024601936a372430047e3936a37243f142bf936a372415f4105936a041222bcdc908ad13d66e489b509e9002e6e4800b1baa37b2326c9111b9226d448b864c87bf27d41ef440593ea1012515c9111dd528a66e48dd2944f37246e84a2592223bb2511c9d50caa23a24a4c207129128862d8834f143f12a425685a48b3b16945e2859c806b00d417b47058fda1c1250ec99f166e1b3c4c549498bba178c2db8948818700d40614a1182d213aa506cb370ad90bce4cf8b370d9e1e9208bc4a1022e129215dcdc9122226d415d861513f60bca3cbc9f50c361e5a421c53f14f6210a49ac5d11269173e4e7898c8b7f16fc2e781fc8c1f183c1584a0b807a281a504cbd705e9281e0b281c98a7a0722055c107015606ca011c023005610ea500c071008622b24fec53d05e927ee4618eb693eb3fc42e98ff28c4737246e986228a5337fc29449f3849a16ca125c7f304962db24f5c19b16d1279e0b2866e8f8f2db46f88dfd0f8d278e2d8834f0b39278601581b293bf00ec194821293bb21fc7cc49db88d617341f84899885e22624e9c6110a21272614985b109510ed61da8bab076d270e1bc83470721091e70282471c0d26f6043842f01d926ee0b381cc855f26d468d8781055d26e60d7889f0b9526de2e6855c856f26d415b87f4936b33bc05d8cf0929f37946fc894e91e7273c47949b383561c9604c83ac856f0adc08287251a3520fe23e82ab107d26be096895a935b0f0404885f481630a2415482f701620eb24d5cecb09863b324d3c09b075d266676c81ed1d963b344868eab12060bec4c7c2b11c1e388a4c2cecb0d2a3b324bec0bb08620fbc4c5497b868a06aa053c0a7036525e61a3875092ef05943d8497591a63e121d7c3ad17c20eba3a8c3790f0e0ecc04881b28a8b144c2a2431180aa0c4447445498a921d424b9c165094122ee1c3806d071d05e60bc84ee8563245c158403f922e00fa288c9170a210ae648b82b88c57245c315423d922e08f215dc917057509ee48b827a85e7245c179472f81421cba139c6c51175062e0c8818b04e50e760d58165073925b619582f8873b119c241839c85370d1414d85a092d727dc4b4ca9b14d925961d983b108a60ab447840c3818601342c34313871e0e2c146831292c716ac2d781fc899f0aac290809f099d25862d7820092bb0cbc2cf495b806e03c2432c92910c925660bd84da92af0edc03283ac92ab10641a184108e8f384c29485430e8d254e02980f492a3000c24147c18f822daa486cecb121a3b324a7ce111bb2182a4a6c99b0931252e2598f90929305a4250494796d61a04275454d8a9a136a4a0c86d131124f612984ea926f2cd4427493582f621da46ac08f11a902960b980a48f3f2cbc3cf492d8dbe088a492c557033d248604d84470759245e71882531c5d08be1178da11b512446771834b1dc1243e5b58ad509d5242e3648266871b107442b40d1911a19540d740cb819603441c64909820e03e41c6431f835602f418f429d853a1682483c52d05120bda1bdc2ad054e23a20cfc5c906f5013e0cf804e920b10bc01e80e683fb07f40fc8b7c8cff19fc27347f196fe1fc456e85dc920329b4612488788320a4c01447df9b1a181c6de8dbf0eb2367c301479982aa)))) (q (q (ReplayFast.packedGroup 6 0x1df453687db0f9e1f642a3853f0be220b411187770aa213142d986b7036a205c05d87a103ba1754099841e83cf3f7c29e897d0eee154451686151502234c18486c68253155c5b4400796de2cdc7978d8d0fca08bc3118a291bb2379c3128b6b1e0a1cf47d88b6d1bde150c6fe8e130c56283468387f50fbe289c6f188a91c520ae416180071c36388c15888fb02522b0457986dd1efe346c1f1878111ae182c30885111d5a07b47628a250c5e18cc0f3855716d1079e75b85271d7e3b545158eff1e222da46d086390cb61d6431e88f704f621fc30a81e6825336343f2822f145237646f38def1bfa2dac5b685431c262dbc50687f50fbe289c6f188a91c520ae470d8e23056223ec00386230c4a18ac1618d07166e3cbc7828fb11d463aac0f68ec5144a18bc31981291efe0f8c3f38d1b0f02235c30586110a2215145158eff1e222da46d086390cb61d6431e88f7057621fc0f3ca810c86234c7c2870b1f361da47ef850d14ca0f847c883df0e9104a65b58a0d007a3a8c70d87f51a0e150c59b8f2f1bb2363439e8ae516d2368456187590c1618443f389950a22346c4f585450f020aec5158a811df63bfc4698f0d1e223ca431c88f705820c243638fdf13da1df453686e915f614fc53b85470e46211441685e30b66205c05d81dd03fe076c38080f4809304c44da40079b1a1f941178623145237646f386251bde37f45b58b6d0a86384c3158b6f141a1fd43ef8a271bc622a471482b90586341c59b8f2f1e0a1cf47d88e1b1c460ac447d80071582266c57986dd0dbe1b8424c8f7f1a361e0446b860b0c22144475681ed1d8a289431786330092155c5b440499d6e265429389cd1d7e2c4c5158eff1e222da46d086390cb61d6431e88f704f621fc30a8a8111a63e143ce8fdf15ae16342bc8219156a079c40c8b32800f36343f2822f145237646f38def1bfa2dac5b685431c262dbc50687f50fbe289c6f188a91c520ae470d8e23056223ec31186250c560b0c6838b371e5e3c147d88ea31d5607b47628a250c5e18cc5558d8d0fca08bc3118a291bb2379c3128def1bfa2dac5b685431c2618ac5b78a0d0fea1f7c5138de3115238a415c82c31c36388c15888fb1d463aac762862f03da2894319803d026a341c59b8f2f1e0a1cf457285c716d23684561854b0aae2ef43ac860b1d6e18443f389951d7e144468d89eb0f161e34401878114560aec77f8a811e22234c31c865b11ee0b0418486c71fbe27b43be859111422afc3748afb08a60f945d3853f14ee151c391873305ea001c4168207098a13dc395881712ca04a40fb87b3009122863c6878b13d62dac5b48b3715ca298c4f6877d0b1a164455f86e915f614fc53b85470e4621144168207098a16cc3408169142e205c4368665114207dc15687f709a52aae7bf83e30fce346c3c088d70c161844288854514563bfc78886390cb618f447b887f0c862da46d0875905762a044698f851f361e743b48fdf0a1a29941f08f9107be3e5415e8fa715560a62599c16909891b1e59b8fb107c61b1c550c6431f222a824dac463136a0dfa595cb091c1d2ca6210830095b32da46d0875905750ede56c83b6948329040ec4b2394022c8c1a64b2784ca06ca592c1ab0f621dba591c2a30bd52a461558a90955b26d42544749955a1d2258fc3e10a060f7c2af82bd080a0a6258ec44f06c10f4e4cf868915ca21cc4a2834707a51b2609f86c8895312a45db84a2932b26544df8990962b2c541114423855a28ba100c53b0b5a108c128820093cf06544f34b1b807a14f421087b106012c6609681fb00d52c5e3678b0e9387270c04381b2962b1a7c33d4b138a4e3b5239fc73f04452c4661385b2961f2b846134b0d9662213a34cc6990da206d23f8c7f116d52c262a18df0910b021444243d397d60eda0f3ca6d0d9a29f439140a396da096c04d8b6b14c2009c0ee81e7039a205c22f82350bc6130405183d292fb096c40c8815018a07742298a6081b72db412d809b12fa0f9406d8a6103ce117a583c19514cd28ee59b87e716d21e2c5b5873d13ca2b9434d8abf147621b450d8681018a13ac229881503ba21a2581c09b04b621a2539c05901d129c629e8add059a00f44f58c27084221243398a0701421ec405e85fb037a28bc44782228d8f2cdc5b589e515ca1ba451d8abf14e21a0453b8a1b018a12f42ed89cd0e4507e60fc8a7284df015413744a58d8e19fc3e185b2893f12945f9849e945b3b2c766890d14591516751854495f30ab41d74af596d236843ac8500958736345b48da10eb22b0a461ca2b1186200a3cfc86d0f3d1886598873d13da18824abc66b03fa10e44ab4af394f22b0436f86e115df12ec55f4ac19336262a1e8c44715810f2678c8f1b07920f445be4aeb868603cc2fa41c9807a0722574c34301e60eda0a4c149028912b625784ad09c61fda56fc44715bd2b9e29f8abe95c7389c15c4ae1906616ca56fc5c7097e0d8423e4add807a29323e9c5c703560cbc3e94adb8bd62b664ab8049809222b2567cdbd144d0c0e18182f695971ec434649b384d226ca1b0c36115811c961b087248f2b1a043ca4ac79daa28aa562c0bb0f3d0c0e18182f490af1d5c1a68a6e8a37266c436898a862f293442b82f6861f0c3c18b851a9587180c22b479988a60fec24c46c98d921e62108cf191e36) (ReplayFast.packedGroup 6 0x2da41fc85e90aaa2ef42a5844701720d6423185c70462118c25985b1095108c609b84af055212a42d485770ff6048c04b840b0ef606ac0ca84ee826f123c2aa8bbd0a96111c05c85eb09be134c4ab87fb095a00dc023806b01ea042c12c813683cf2dbc53f802a839f073c5c881cc83a308c451341298fbe289a08cced71455044e5b7802b000e0d642e3873d0c4229e4089862106b2171c1fc873d14f22afc50989ef152a2dac572835908c6171c09a85e9162a27ac1118b6916da299c0de86810cf61a4c2a58557177a123c27585db013a094c08c836d038620243ab823503b6095435e87b3006204a41d84113957e284c1fc873d14f22dac55f89ef15ca088c340811309d504a615481aa82332da45178965055a122c1d68119020e114c21c895711d6187c02a843a82271cf453c83590172111c55f89ef026a17a4111881916d21bfc2a5809d0bea048c09780f281b729e43c68aee817f1b0c4248ae080572dbc59b802b0a7a001c56e8463092a13241ac85c713d62da408980bf160e02f43d88099042e02142c440bf96de2dac015853d007a001c210830316da2b7417a80db16d627ac01e853d08c612541ac85c70d1220cc50884af088e0f4456d80bf0f61036e23184950992171c39e812916d227ac01e84210a7a094c40c8815141629c40fd80bd091e036a094c8490dba16ca089c03d0a7a02e4223811303b607340b287b107a2025c15180dc8227111c05c853d0452200404b87b102ca199459340dd869a048a06dc7ff036502fe0b281cc80ef25dc332402b800e04a45b78b6901b62ef44f5811306b21cf405f802b07f60fdc56e853f157e11fc4f6868d0d1601343b7402b817e2da406e89cf0dba09cc3c689eb007a10841ac85c716d600ac4f684bb037a17c4349809d075a13041568a2f11d21c3c33987ff0d2a19ac17e81d1081601dc3d8402b817e2da406e86dd0f1a27ac01e842116d60d642e38a6d0a7e2b7417a82d3059a079c12984b5102a0284015883304a610341fb84b50ffe28040d980cf0769079e0f388cb055a1c944d9847d042a059433741e7844606f42f886a90f62027410a8232817f0d6436d840f017e103456e868d0a7e1a2c4f68abe8253036c5b641178cd6073206dcb6b16de001c01e842106b2171c39e878d16d2152c5de85550172111c08b8b6b0d1220cc06d8207055a12941e98222822f04a4129824f04a2045c4f7887311961a6c5368861055a14fc56e82f505a6042c56f8b7d152e134a094c44716d21e344f583590b8e00b43ff8129088e0d642e381bd0be2027426081b30cd622dc0b08a8b0fa904a611184bb119629b4156853f05ea028456d81ca822f1e2c5b5822310da1a042f885b30f86081a089c55716d103762e3835912420aa4223809b136e085410b856b0ace1f5206dcb6b10661a2410384a50f1a232c11140a39436284c55f400796de2cdc0518ac10dba1cf457984631336126422980bb000e036c5b4809b0a9615545838567065e037206dc6dd013602ec2e88b370e7a044c29d88b9117e2da42aa848f02460d343fd82450325028e5b58b6f141a04a429e8fb11bb23cbc59b80071a0e118c08b803d03ce346c70d8df10fea1f7c5138d8d0f02235c4a78e2305623a8c3f2822f1452379c6f185291c4e0ae43f08eab03da28943118625047a18b4762862f0c660c3c75b849507c617444f5878b0f1a2da46d0854b177a1d642aa897d136e1f8c28885450c2628ac13d8fdf15ae036c2bf89fd0952128405184e102d2114c1a684eb0e66101604480ec83cf2cdc3f341179d46386c5b585431bb22dbc50687f50fbe289c6f18d071b1a2cdc003812908c6079c3f38d1b0f02235c3048e0f1c460ac475587e5045e188c5148de70c4a08f431685291c4e0ae43f08eb71d8618bc4cc8a250c6614f41f18f7f007a3cbc7828fb113d62da46d0854b0eb215544be85010c2214442a2861314563bfc78886390cb618f447b887f0c8609ec7ef8ad714ca3e447cc8fa90a1a0f841ef82bd053210142af85031f4e3e547c288d3150218547658ecd118e24344818705098a05a440b81171222128213dcf7f1e0a3bfc788865b11ee21fc31c863d15461e744a58f850952234c2d68a8114ea231c30a41e78aae2da20eec709155904a67518e1b1b1a1f941178a291bb2379c5b58b6f141a1fd43ef8a271bc614a471382b90fc200f43118625047a18b46838007166e3cbc7828fb102523adc3f38ec31a3627ac317809b0f022da46d08ac30eb2096c3048501133238445128e230c660ac475581dd1be21f8c28885450c2628ac77f8f110c72196c47b82c103ce2a0446984f70e7a2dbc0948b370fce001c5b48bbd1d6e07744db8217042a096c04d878d0f1627ac5b58a0d007a17444f6845f14da14fc4be80db05ea028c229873313121bb4436800110e606ac430804d01f609ea27bc3091fbe0f8c29e8a3b154109ee335843a83cf37645b5861505763b2c766890d12060bea0eecea31c3637645b58a0d0fea1f7c5138de30e7a2b0c3048b370fce346c3c08d8d1a0e36845b487590a02384471182b11d561f9411786231452379c312823d0c5a14a471382b90fc23b0c3178999144a18cc04d89eb132a2b9401e8f2f1e0a150c30885110a8a184c5158eff1e2218e432d88f70582079c5b5873d16d227ac5728b3713da)) (q (ReplayFast.packedGroup 6 0x115e70782b8800f001c5b781ec88272b2c0d54351820a0adc68d80bf1a0d001e00380d0861f2db4585855c800f001c29e42af94f22afa135c6c30cdd001e5b7800703db246c48f8222821f00f421080ea806b104c5b64007950e001c5b789c7166e0d4401e865d0e7a2db45b48b6f150e001c13585570a9615541a88035166e2dac56b88651406281443684df044500d67ef8b6b0a8637bc6c687e5045e37646f38dfd1c261d641798d07056e181c5678de311520ae475187e10016189c1618eb71d8618bc01e84631f6200d401e8b3708c6212422687e70dba066c339843104020c3c20181cb01d60bd42dc810e806b0abc02484570c16183c75581ed0c6612cc01a8421061e0fdc17a84b501da048c38e808900be15244a88a1089670bcc01e8b37138e14e47978991095e10c405d84b501da03ac044824f04a2284470d87090966231c30a465d95ba0bdc2188990821f043c0fe435196da2a1c1358b6b16de001c59b89c70cba29641a886e111ea1cc23efc7df16d5232e68382ae918b006400b801b0ead228676c863290e7274c2a18b6a90c313fc4fa485596d6183442a485b8a4e3a8a42ac54313a5210635e881712790b5e43e88c4854b0b5c152483f85a2291a365c6cb0cdd1f6e6f188a88e670e0c0d543e7818206aa01ac46316d614f448b87db02ca100c1f3803506b91cc62318a208c2b3dfc7558ebf158e1b8c31b863d0e6221fc47b8f271e263bec30a87330c250af64a2834305791cce6f7873316d9202604484ea857b0f0c2fa4299857a0a6213dcb370dba09ea401c09102491fd659a844c8fc70dbc49b47df8d1220cc4a447db8b6e2b5c50f47bb86b21eea158c60f16120ac23ecc03d16511eee22387ba889b1b7422647d78172237a3eac8fb1d8501fe10b807e8f9f09444b047bb8b9a2152135ca8704d51ece38285e28f431a2441984ea8f2b18241f746ad8eee1ab4129808901cd0e0e05a838285db21cc41c42b5856a0bb23b7c81709d51da64548aa48c8727bc3214749834e10ea1c0c5af07011d0e08286028e733b6436d47019f0e3e547d5850d07c20ad438082ec84d71ce45b7800701a209ac0038b6f0dfe1a8c2f88b6a84d72db45b58b69177a096c1358a468e732dbc00384af0dbe1bfa39bcac70232243430982fb13a51cce5b58dd90a862a9a068c50f01a11c2e7c38f951f5614341f082bd05321c06554850307c63e9a32ec9c712990e0e04b812487030e041c185ab0ff603b22c4cf131e4d117e0238482826b1dec47f40d18b620342070c09b0245034638080d10cba162422f8b6f000e1cf409a878b13d62da453f84630952138c2f488bd04fa02e427184e107f60fb42b389c710da048c076888d00be23c447487570cd6120c47e805501c201aa380cb6f05e6001a32ec55716d116260688b6f000e266c52e445f81a22dbc003873d117a036c1a8c6df0acd071e5b680c3035603be10b8350809304ac097812d0091034638088bd026a001c39e8b6f0f162da42ab854b038e10842f48b6b007a02e40688701117a04d4003873d16de1e2c5b485570a96071c2108bbd16d61bfc077800716de2dac37f86a30be103be5b6825b04d60bfc350814101720fec43685f108be0274091811d0256015434a873681a3118c29e89fd15ba1c2c1f980eb01de12d4127808914221c2419d83390e6e120c02f81230d420344517426b96da172437f868113d613dc2c482331032290a0e3c03d150a09ac52e89c7111a02ec218865d11e2071c23189fd049e094419d81dc8e4b093c384470b8256010c087812f13691c065b782f3000d162627b82d315ca1bfc0de87b108fa162427546ff8cba088a1a8cb6d04b60d42364cb010ef91afe1848f9907c63ea43238a9c862710bc189462d8022003c41f4147827a051c35f462b82761b22161c62b058508f611e82c287bf08f431642bd87be0af215ac3df056918ce51286328dc7289477f46db944a3bf213bc277145108be1178a28857338a415c46c79b7e289a34bcb1716dd1a4e42f89648d172b845b7466f961e2dba321c91513ad188e4db8b6c8c431b3c371461f803a1ce205fc0bf16dd184648f87948bff11cc58342018bd2080223ccb1116dd003605b800c853702ec4f9428385060a6a0b6c47902d917ee3dd8b688b1b248c3a14465868a1192138c16904e102ae03980aa8b1305a43eb4511806e04b40fd804700d5091612285108ae7288c52b456793361e922afc7fb14d22df22aec76516da1a9442d4545966e2b0219bc34d0241071e4fe83370a7a1ffc2fd866b02ce071a061c2d3018513de10a82170f61137e35186fe895f2cdc13544ad832e06540d544a58fc61442061c1970185125670d8aa4847708cc031823a88bf1a5c37f44399c1e183a1f7cb2b129d0ac62ff82b087a7271c38c430f881a0fba181c9c7114909ee4e58a58846326c453e823084ab115c30442459bb21f8a118c8410ae5079e4cd8990826f267c3628a38822721fc7c28f991f2a3ea47d3850d163d00ae4d78378800f001c1ac84630b8e044c0158921095e16c4254402b800e044c5b58b6f00560d6423181e704622cc45b48245177a0d642e385e90b2615e42ae84a914ca12bc09b4245840215542a584470172171c5b68a65026e0ab42578743095216a43fd8123013a17c4111423183ce001c08983590b8e) (q (ReplayFast.packedGroup 6 0x1e2c6138347006e2da40fd806b072616c4127825108760934339886d04c20d5c14b885d01e60cf21abc5cb055a21b4511888d0b8e122c2f583bb0e11061e09685b1068e1e142308b6913d614bc0fd81cf02ca23141298c27030e11b402583e90a1e0a6c460418796d2011c21783470b620dd42d883470f0a27ac2978b6903f6073c0b28037102e11844628a5b0f16309c1ab850f0fa200dc0fd806b16d6094c00180f5112203d4126825b0ce62db4436897f0e0a061c48188f0912309342ec88910ce50d5e2d883470f0a27ac2978b6903f6073c0b28037118a1e2c61387e70fa203d4126867310da1884000808506ae14743c848c19182025c16c489181121882287c9eb184e1b74339824d10920ddc5b6850f0b391f46064888105160e123d1c04716d10dd63c289eb0a5e2da4491878f03f6073c0b288c50f461f44042837501920b8c01788910355248e0b381f7039d1e8e20e87af071e0214064828b05c600bc0d546ad83321de2209c5b316d20934029819b04550fbe223895484ef09dc6d9822f0fca36345e18db483ff2da40ff87a284db14fc5464041808209b20dcc4e303710ac61588b6a84d309a42094045808a1ab209bc913026d0afe15f83ee92330afc51c486f84462dba365c6cb16dd1ece3d98b6a8d9324a436447cf8276088a1bec37d16d11d765988a208acf27a443844339226159a131c2c904c50d5621987ce858b2454437407f86aa01fa13fc2c504fd1c4e04389b08abb09443ae42dd849a1c4a028c2dd00a10b7e491855c809f0b7c02746a192321a824f3c4190d0523263c682230f1605544644725881a2da439283b905a61ec423389e693a3274454c83f48d832a4c3604a1f8cee09e2392c2d30e4a0b324adc15514fd1c9610a81ab042d1bde2e8848e87ff0de41da427984f20ffa040c12b010203b2053c1f1004a029a35fc297095106e6270834d03720944392465788d61bda034c06900be08d2039c07300ca08d2322c2910951052635f8f990c89051601e8a1e828705140a48143090506e64ad8657090506de2248053100d03a60dc81b701d129d6095865694e310740428386842714cc10944a38516128a13dc91304f509ae1358b6e94df0ab42684a6193ee2982012c1f1004a08aa534c6dd139e0312533c58703d72efc0f5438b87820e2a38dc1330e3523e647c81aa80ff021403f4a1b966a286a13fc2a704fd0a86150892494c710947934a61965e2a6c4804a5788a6111c4c6435781520d5c0d546bf9f220c247cc86be8b37174c580859a90e321c441c43b1855a22541d844d989b206ca14ec2810539290e0d9828f06fd28ee01c812d01d5044e32d88f71f223dfc43f8f990c8e0f8c0894a3987de2a921d9c453138e0eca51ac08909d50e864e383a087b70f6c3824827850e0a3444081b3069a209a32ec25b0cb920f641e8b6a89430a2c2504a2b910206ac02680f494532da433581b302e220aa513c0270365287e0508a1e944b01544744a238dc21b7c2fc4a218fce1e2c3c68392943f0d3407845f986de06bc1c985f8943724742b649b580d226d250bc1f70cd60d3446bc08701d90c4e33a831285b30b6446b475387261d4a506c52f12e5197e56a865f1591200e09588028fef0214076419d83ee07ec33582a30fed005628e8b69002a16442c9819d110b22043bd8885035512de45d84b693eb0934339482395aa24a4411494f96de20b442285b28d1b2da40cc8553129d00561438591002a004c5fb835b0d1927ce129883312092786125861e8ebb10cc3ae406d80da017c1d9487980e201841d9438990f20e224dac07310f226d24ebc61d16d236846d4886493ab378c3e38dff0e8d26ee02f8065071126de4e3889511d126d6039806907110d161a282a90bd526c61e08091025602ca1c8c293072124d601e87ff0d711fde3fb848a87df0adc30e8da9159e379427a83ef16d511de15484771269266620e87d68e9b2da40f884d70cd51cb63a6872c85631404158497d825629ba252cdf1094925de148866a92cb346c3c08604841711d443b42059b6636d45b4820b04091c4e04e87130239258620c87fc92bb1af405089e092af0de442e49518766114c474494f83f6012c22d494b86f219d44dd4949912a275447448d188ce122a3aec53b0eb91e5e29f852f12d504e62418709008e096409c81208d7f3e447c38f951f561e5a30dcf910d7d14564ce88d0856b3e447c38f951f56186c15a861903461452463c5c90b3d136624182a109b1161e12688c686af02dc2c342a586ae0a9249ec091023d245e04c823292230984159456f960a15ba471c2a106460c8246fc66b03e9235e02781aa85db27a4176474b849a1d2a102c20503650df612d837c91ab1b7c47147978f2e068c28a476193961b744c441a39f220f8c3b041a18662295a054c1a30341027e04f80a91055231e0be822a91530934368487596da096c11948658eb22b3a267c5c7099d1f2e370886d02aa172a30ac05304b618523d0c5c316f910062008a3484672db42e4817b04651e565b685c90f951cc66f188751549098e29982628e3b17344ae433783d20cda316c5c70c59197609588d48c2b113c53041139e0a2a0432d88d30616044a0d0c1a10355183e6ec8de30f2a2daa2dcc6dd0b9d15764ff87be89bf02e412d809b088e08a2259c7a116d5) (ReplayFast.packedGroup 6 0x1e2a0dfc01502ea12044ec86df0dc20dbc59a81bf100a288c49b865f052e16dc50645a18c961b6224fc09b069a107c0238924846f2db45b4825b046e0d1c36e86df04460004498888f00fe16c444b86f1168a08544d8423793ee05d44738b6a815700640b3849f015608da0bac62915fe2db42d08aff02ea2da22d0c07f0f1621b400085a103562da4331462995fe2db42d0878b10da00043428b690cc516863c58aff16da1b7455c8ab3188202ec5618215042e21b437080010d0a2da42d0861504b628ac229844707ca2a6c09589910c52223c4b48897116223c429f897f00622a7a561caff0de22da254fc4c305e920961ac84de83d72da42ab817b104a096c02981ea92af1b7459a85fc924b0d1c4ab48c39e0a09d2460cef10c9623023fbc0bd0fed1f5e3218a84894f2c5c474441b91862b1a021c015094d009e01380430835184e5b481fd033220aa08ccac7023227ec309454188421f5a21bc43704a21502412cb6900a6155c41242a7854e24921eccb6f0f090f561ec83d503f9292e5978a648a470b442f98522946f22ac47543e980a60fa24dcc1990042007400c854f14511f066988d2f026505460a887c092f3030c0d5489383d608aa2b7ca9f109a2cb42b748018e4a291a3edc13d0276088a3d0cb4b144a21a222fc4e109c60d3422380f51002117a39dc453139e21a20b7c16f16d11cc65698a368c63224c4dc462f96d2147c0cf80d900c5183e22983e5114a03b2301c62f0c6227ec76145cf8e761e822d7c5c712f116ae6ec89d486f716ac2d78b7c825304a45b4819a848f0adc301412982522daa0c4cb370b9d04a609481051a36273c0c482b71a0e183c5b68b6f10661b0c10a8b4908c62da43bd84790fb60cbc38b837b0d210626094860f16da0adc6838b6f10662b0c0828d1b0d86085410b8b49139e1ec423c8b370e2e07443c5878d0fce23ac4748731113e06245258a39048d2b0e10a82170595183e09482b71a0e041468d8b6f109209aa094c1291586183a06fc0df01e92d3e2f485ef16f92d3616782d509292d2e029844910d11a2e367868a96932d245b68b6b0b921cf42318b6903a205ec12d873114962a6c3a64b4996de07443078ac3020a346c15b8d070d8621243378b6a968f0d3413e82a309150fe61a783f8904b2da40bd8824968b008400d89568e6337c46ec8e1b0e61038e45d83870cd6038c0e547db83a2125624a86850fb525360aa894c9687386c571460f8c1e386c5524b419fbe165a59fc0f310b9226616a8898967b212c3914b3b8dbe1b8454e40f983660de4151838f01f2122a3b5c0250ed607c2259c81716d62b942594561803e008400d85b110f103ae07580e50ac10c3618682f8946b09f4091432d926a06540cb832c92bb108448347ff81d61ffc4ae481f903e28d40764b3996de212423c462d8aae18b2577c77103551cde28987368f2337f470940a794f2029a39bcaef0e6d10f61a38790876b10f41dd83b49667120413143ff86860ffa595c2870dc92ca64cf87038d121c0a593ca9b157d28261bc81b300da0e220b7c16f03ee2a8a3cac1690cd918a623485f883eb2cd431440a7807a14fc504404b809607ec0fa406396da05ec01287950466018c0534b1f807607ec0e54303966e0c0a58bc17f11e12c565b481770aae08aa504ca0916250c8e2ad82b285fb0c8c17e4b138a7e00f417b4b11931a30d44c54b0f9bb20ac24ffc37907111c364ff888f0e1924be1a3891686c716c41b146f5925e1bd21d3ca0504320e9c37a4b09885e00f433442a585160a92583c3430d752c1633e86d68a332db40bd85188c372cdc53444ed91ee234c274c2c10c3509f613e84e909da1fea580c5330592277a579cb6f0f09245e2d8878e8717021c1c545fb922e2db229ac313039500ce1268b69008e008c2fd80330a6905d65b681750c452bbe4fd8ac695b72dbc56d818695c33afc46bcac711ae3b32304cdd916d637e43048df115bf0d445614adb96de2cd448e8acb0b26165c5b485330d592b2e16887e685fb0a3417e43ed87da10c44c84ab5892e1914556c01f0a1d2aae05c80bb13112a9e24781b286c7171c1b142fb82aa146a123c54305f62db4001824703650b164fc82c492cf2cdc3b0495f8d3a259c4af4aa396d207c45ce81f2954327e4536406180c201bc11a45618ffe158435747db96d637643ed4a9d835e22344dc4a99825626f254bcb6b15ae1a242ee40a7814e05c40d94a93883a1eda546c9c71226079a545c29109c22842543c6fb06d928e62e383470f0d288620e850e8c8b125c32249e9808e03d24ecc53306b61ab21ccc1fb008e04b401b839900d5074e0fb816703a526c651581ab12fe0d321dcc3b903552666299803d01c925fe5b4819704b601342b4476d88c21db24b0c5b108c6231a3aac5c908c61d524aac0610471240e09e813b0445235e563873712063b2a460c4251e4522461cf886890f3118c32247d1931222944c880bb0862143a322c1b309061912066c17d02f61492063c0c7019a0e1a08fc5cd0136096c260811f10f206ca3d0c34f13310fd654f83f48bfb273c2fe46838a5e125a287c34d11ae06ca1fac9d907e911b6168896086eb0b543414187868e1e145b489eb0a5e248c0c385b10f1e10ba1abc5bb0f41061e5b48047025a1e145b4818713d611844628a5f0f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x25ca4ebc055049a27ac21d40b393b607dc4eb406180c202ca4edc19b049a015421d45d9902e17624ebc1fb122d26e65b685cd00d126c614985b1071d047e0fb81fb1362047a4dbc19b087526c62288877887e258a3cac2930b620e1a1b8c5d9098a02241b8467f85ba19ba2e9cfdf0055134e16e804d16d1124e33f822282e7138c23181730b92134a047c08f0256049a10dc0bb018a02e20eacb6b15ca081c10d87950bb5060e56a81d5030624c41118b6e83ab11ac29789eb0efa174c0ea802b16dd07561bd8b6f01761e143ae892d030e051c3a582ad10ee122c24981cf03aa075c07a47f5934a0e4c3fa4991925216823fbc91d1591009e4038026826704cc59444e99e523c8c183830b09d1182670d8b690eb2074455d86090fed25ee29789228edb153c3b64955953626da260c453138e026c26044db88a62c0a1bdc463091d062636e841d0862062207ec02100360abc55f853f007a0a3421781f905ea0ccc19a80fd019e136c2aa837b1249036e3c6801f00422cdc4e3889f1322262421886df10da12ec54e80db111a2afc14b88f10a7e00f454f406f80de25523e0c45307ee2622381c8330e051e962d8859c81bb111c06e42b38f820aea0afc5b108320aca007c00f0d0a057a2d0c9a50f490d262d088c0839b3be477d8a511de2266c751407d869225ea03dc07d00f607324acc54f12b1238e2ab80530892238a252c5d7094a177a4d3c5330a45263e7828a808c67228420f86328073108401c49839466044a4bbc2ab0ba2113c4d346db8e721b6c20fc9fb1d7d025604a8053069a02d420f41f58dba07d2484c0870709161e2eb85870bbd1b1e09689e8856f0adc3638da1048d12462488a429127224c5b447f79bb22dac4c787f70a8637c455847278aaa1c9a3d5c8150edd134629e88408197242406584d087ab0f54335479584a61e522e5c0570465126e14b82f489130a5c54d8901044627ac5b4888f0cd6172c0e7891d0936122438e45c5852616c453845bd8b7a17143d5403980721aba1e7c759159d0f1641583c5079e19aa43acb6d0d0a21d2309c06d01cd13362e382ab16390f1e0bb84cd06c206aa1e2cb691056184c1e283c70cd5257622989c70b5d250e0238378926f271c49589888f6f114c223898888bb2dbc36e845c80cf0d0c3db86bb00ce06ca483c46306fd23ee6fc845683cf24740f348e780b629ca1a8cb3706a1041608286c71b421d0a40fc81f16d51b6e76d86da8dc73b6c37146339db618ca458ced90dc5180e47d8602912f23ec76247e18fc2180a15cce1105711fde7088aa4845f08bc6f347ad845e37a2005c22f0015182e3d6860a8c0f1eb46f242b7856e181a30ec2b70c390416082860687cf0f9c5b444b797ba12da317c62f16d9018e0318b68857f0afc587401380261fda1f6c8bd07d90ac615f82b0907327e441c411588a20452439c91d14950fa61f48b688a830b1c2a040438086276a170c2e112b91a2e3458b6e90bb29e45894363868e0d8a41fc9f7161913be0ca84ee907b1e145b747cf93722da209ec13d0f9d0bb648a82ec82a305340a847e3837a11622fdc9cb113e264a2b3c99b02aa11321e4c9270acd0d4657985fa84ef17cc41f423d8cd6116a107ce1b1b4209dc5b68def041e0d4411e89d707911d1e41e8b6f166217ee6d0827703a217ec70d823d15c61f8c56f8746907b1e145b74837888e2c0a30fc0730c3d0f261e48ae28fc737a43e343df87be368413b43df801637646f386251c360f7a3d0c35b120d1e46082861c8e8f37a46f285288e6311d4356462796da37bc2a187908bf7002c6f4862483a714f40e943c99bd237f43a341bb9a361e040dd426b96de0846424826a841f37bc5b6800b0c4e18942a18ddb1bcd0836108820d041e0f221f3c44709f2011c0ca819707cd009e01381b28b2f165c2fd847c8c530b4c314439583aa0e52277c17709dd1c365b58689107906fe28081be8da73adc75f841a8c531074166803d063d173e4d286cf1621170e5b4850f142e096c4d780470e91169e12d87a08b33130c4fe44b78da6169a252cb69049a05f4533449f907221b2191ca0d05b10ace149834f096d08de1308455064506fe43984a482eb14fc491411584c2170c2f782b281af05940ca897312ee073a035c165039d00ae3c5886d037e035c2d88b31017627dc54d890113d62da44b5853f0f160d1c0ba82df0056118c11b402b8eba1b3c4028a230e1a22c44918b450e96217424f8991124a00ac33a8453008e18a401b8251024205f4035836f022a20aa11bc6dd000227ac5b48347046e164c2058599110908de0df8b3113ee2a6c05d890101ae2a244b5853f092e1f8c11b8561088e16c44f58b6910321e2c4be8757083a20144c18b910e1a12e439885ce8fc706fc4fb8b3101762a6c480896b0a7e035c5448561088e27ac5b4809702461d2e491834c8b3305940bb85988e630d1c4b98b6b0e622b541c783850cea1b66044876e81af06fc59880bb13ee2a6c48089eb16d225ac29f878b068e08dc36e86cf10da20145118001111e24dc44b85b116d610bc01e883712862d1417a8371142e1cbc04281cf04a2035c4a581651456197e19e836e8c970ef443546298dba02ec096804702461d2c07a436f84b2098459f41bf868e08dc21786df0dc22da43318b6b037e02141b887e3100a) (ReplayFast.packedGroup 6 0x7fe269843c83b32b9455f819b0a7e205440b8947076a1eca0a4c1491d4607fc0a0414988c605240ec85330e6107661a883630a86341c30e81bb079e1eb42d58b430fc23cbc01e8ae5166e3ec42a88785045a3f7c6c681291bde376475588970c6607643f186430445050659b81590f16297c4a6815505f623640a0873e83ff2cdc0ff89f113de146c0f641ff855e05643c588e11299076678287811a361d646838da10c02144c08c86e31e2218e432d84ed131e386c15d41498f0a2cdc0a489130fc61bfa0a4cd8d1a36341c30e81bb079e0d8c3968b4d1d5621c475b8ebf0a861eb42d58b43112e198c1678e1b0eb21a143c08dd90c0a2b8437183510fc218cc4e9803d05ce294477d8f130c72196c79788f7058237bc59b8f911e0a263c4698da102920d8c59b8a5302b209bc32c8505123a2b943be8af115f6296c0cc85070b8e00f402a818306f61d2c0628a45085e253c3e08383119a01141af81ff13b2076403c84d482930c244308fdf02910b9e5728ecb05d20b9c02244e5807a094c40c8815085e1f04309819c89ab139426a472d807a2b9459b8785045a37bc39687e30c86088a396c5511fbe150c7978fb1166e3684396422d966e0154112822d16061cec0f680c507ca05643c586df10da206402284bb0d6e2a0a396c3511a0e187468d81bb079e1eb42d58b430fc204a475588970c66363478287810eb23764300851302321b8c78886390cb613b44c78e1b057515465728b37123a27b43be8afb132a1ba43438a7710e61c8c4168159098a17742a887770e5a1adc0da468793da2cdc53688dd11c211a446442e98f6a0074765898505d21a1c3f781d48ec71d8c3ba4851966e26544288afb10e62bc446482ad11b2122c24c8a4106bd21ce2a388508ce3244c37f4517837a066c338440d8c36108432a86dd007a2cdc308884903361e1425d86730446232444182ad11ba1c1455f853f03960284206872b03a9103620683fd076e0be21dcc0bd0771142e01e842f05262c245eb89fc847b066428b850b133208f22a0c34f0a8121c623a826290b301fc12d817b0b92207c061808f0f0a11f40cd843b01fa19aa422c4251e0a3bc47518d0715c2230c469870b0c9e19243c08ad8903f153c13343b58d6e088a189c19b1029099e23a873684bb0d1c155855704ce0ed412e819b08b6258c18940ab966e1f9c3f180aa82771a6c59b878b044604ec17d48098c9e2b64324469d92ce24ac111458796da1a743f785868c0b37bc5588da10c09172e44f85ca900f28e451445d5905a21143f585d48fc71b7c49b4793966e271c0ac878b113e1c1c4a0474f903e06ca3a2cb3113da2162219cb3710da10ca216c64308591cde0cc89a68e2b015439e88928a47153c29685228e0708ec46f46db8d9e00c441984788da3227c18146c98d9e00c441984788d6b274c39b467f966a0e4c4c5467980621b3c41984788caf055452c462b8e7a2b9a2fdc05502fa07ba2e5c679035d17065b68b0b0da116fe49388708b77096c3a74039858e0ca401c43c18166274a030c5cd068e024c1e089b9136a0182265c2b90a86115a15ccabb05710b6e16d85f30cad023e05c808e87ab10641ea4107820e12a2263c4cb098e224a2d2c6cf166a26422cec9630b39162e4d285fa80e301c41f541b78cd615ac0db4581859a1a4207dc419052612244d88887115a0bfa055c927044500a65f48b6d0bfe00a420c84f70f62172c3ca402988322fa44d8879509120a4c29e815f13ce0bfc014858b0b02239407d8057015606ca2a2c7950146285440444f9813a21d215ccdf11bf202cc15c44d395aa1b22225c5c108962442244c2930b6222ea239c42f010a1e52238ceab01a510b632a81a0884f245441c43d5852616c44d888bb07a90e3e2d8843b004607dc43c41e9903a29ac249406786861aec22384f903d2019c0d942a58e4a2b74347808d0fc619c2046c289051e17fc05e868f0ce21a140de808d0911099e0bd85571125095e23882a4846307ec33a838f13fe0a344dc866a830310ec0fd85ae82a705944d8866506f104ce5908230823b2cc448e8a6481bf028c27540d3912e1b6a033c067127902ce6ec8ab08083114c22388a480632cdc1a380b300621c54387890b0b7d00c602a86cf0166267c52b804102b2093406f815301a6109c4c0819b086604cc3c58a6b10e606bc133825708e211cc2b58447037a2394269869f0d46060404e8359009a048c08e826108f2094c4188031026212b410086bd03fa07dc2dd874484af19fc20785b10b8e16920a9c99f0d9e264c48d891f044504ce21d85c708c6067206fc0b300821b3c2a2862b1236088a069cb6d16050106020834b01660d0c50e40418166010406987150842267c3678b371319034e02a824d01a6010605980410e2a1c3c48585be80831b3c059899f085a093402a86b501be103407a813302a609bc32c825700821e4a06fcb370166037a35ac0b3133e1b3c59b8a5713d600f412680550e06030c06086b5081e1e1440381168e0702cc59b80de8b7f2cdc4cf86cf1326246c11141338d9e20cc09941178a7a039417b82890356059408b442d82ba056c3814427849a024443440df933e1b3c4c5862b1236088a059c3470166106459b80b3085a109c4eb84310d9e2c444c6845303ee07ec2df875081a7034c06f49db88e6)) (q (ReplayFast.packedGroup 6 0x21b406288d9137e273446486810be207543e687c90fd6100207cc36706ba1ec434740f19a0e1e0456c408f868e0de442f4079871603e203ac485131100fe217803d166e0d8c01f86dd0f0a066c03a853308ea1ab416782d50d0a2db4424867311ce051c429407586c600fc32a878b0336023c1a786dd085e00f459b87110e2e011405c8673113e03c418e88e70cc2040c08084bb08221ec403c80750e2a210c55f408f83361e2c59b803f0dba19543f3889f008b015438b8673007a28e448280870cd610ec088889a807f00fc4f6843c807f01141b18055029e023c0a48987103e1e14061804506c601540cd892d0002386c3428def007e0abc46e86aa807f04a47788d070c3a06ec68d83cf0f5a37644ea8b431b4236343ac8781037e3ab406983510c06105c2a086d31df23c4c31c8a631d6e02e454c85431d4605341a4830b058200fc269843c807f36842a08eb7103e3ec405c834f1bb21e0468d842f1de23e443ac8d071e0a28e421283ef087a192450b857f060e10ec21b83091f32191c380803f1d960cfc172836e829f2db410b821502f6096c38a89b7029e21645b6414f823e11d44ec411f96da05ec12d8715166e01540f581590f1607ec0fb895d16da05ec217811f0176285c06d8a38823f07dc5b6825b068e262444f811f0461052659b808f0f0a0d8c02a819b0292134c21e414d9b4206fc15d8a511bde26ac1128568829302e4061842f007a28e41f78a17059a10ec12686730e420c7a047c159007a2cdc02a808f14f215640a480bb15320534299819908ea1ab41758b190f26201a0a6c2af0f16237443684f30879052601e8b3700aa0d1c0a4853308ea1ab41758b190f9e257452d8793131a16bc45585c706f22e9c3494149966e0abc3c588e113120e4c21e408f9e5e3a8c0478149008a061a0a4c3630f0a04a4683861d0376346c1e787ad008a37644ea8b431d563bc42388d8d1f620d443f08417085e01542e38347084a18dc3c087591a0e37646d085010176150c778819b1c36274c28981191df23c4c53188f705820524269843c82931e047788f911a0e3c143c388c3142e234c21d8309044a3e646f7864710121c02047c045030e0d8c0228d070c3a06ec68d83cf0f5a37644ea8b431de22cdc3c2812908e20d443f08417084a18dc755878b011e271c45a408f966e1e146c68da11f623cbc3c087591a0e3c147888f271c36253c0df85130232230c2768fdf15aa0e4c3be808f09f9051e03a89d8811f12f4470854714d901161b1804516da023c10b80550c361c94347847d0ff21a12047cb6d042a085c02a8b6d04b605ec4db81f703f6051c061808f06ba1c940e3847d053a06ca0a3cb3704b626dc0fb8b0308a6031410d86df01ea0d343388a38801b065c0064045828e011432a8611097501160a389ef13e221b423f8149166e0d8c02a8045017219443c284bb06b2291c2e38447037a17c446a82cd0f6225f425682dd00ea067433988b6828f052440f822d029a05245238149103e0114201815d02c617540bf843d0b8e2cdc37482e715ca2474269877d15f62bc41d5835f090a071451f896f0dbe218c0a38222829b194c40f83590b8e10343c5842c8293186c1b185431a0e187468d81bb079e1eb42d58b4306a201140ad87850252180c0bf82d71d463aac44b86331b1a36844868781007a1d6402a814910e2066475b837d1d7e37646f78ac70c021b8c70d8a511df63c4c31c8a5f00aa06641be8def10e23adc6ec8f2f0f0a36346d0890d0a861d643268f2911ee0b0402a819906fa37bc4388eb70f9e11d42998dd91e5e1e146c68da1121a000c0a68543166e3e443ac85c714b6211c79188d306123e6432381ff1fbe0ad44308f051226271c24787d082933cbc1b185431a0e18740dd83cf0f5a16ac5a18351008a056c3c281290c0605fc16b8ea31d56225c3198d8d121a053c59b8fb1029227c44f689ef1fbe2a146ec81d882930d8c022815d02c61754683861d03760f3c3d685ab16860d440ad87850252180c0bf82d71d463aac44b86331b1a24340a781491fbe3ec47978543166e37640ec87e30c86088a173cb37106a29dc28a41d98f02341c68d8af51b421d6470d81d885af29e44cd82d683ff05740b185d502fe2b9448e877d10a21a042f887cd03a9076678287811a36341c4e986b50a261b8c78886390cb613b44c782bb14a237bc30a8eb682932cdc48e8687132a21ca022c149103e291c0228ea3045a27b421e40458f0a0d8c01e814908422b94022849d058e3adc0618d1b1a0e18740dd83cf059a12547558ebf0a861eb42d58b430faa1d6459b881f1b4225946ec84f71bde2ac470d8ae10dc60b9c4e98a511df63c4c1a887e10c6618dc7d887811b1a076432689ed1fbe13a427f81ff1e0907661b1803d029210845728045093a0d442a18d070c3a346c0dd83cf0f5a16ac5a187e1058e3adc06182cd092a1f5475586331d7e1d6459b881f1b4225946ec84f71bde2ac470d8ae10dc618dc17389d314a23bec78987811b1a19347d881ff1e0a076427f8b4109d107661fb80b912fa171c59b881f1b1a386c1638eb7007a0b9c2018da115ca1084022849d1bb23ec43c08d1b0a861d6468380551e0a067427f84e91fbe24740ec873d11ba066c46481ef037a05dc3d8422d90fa2cdc15781590f16237447087cb0cad) (q (ReplayFast.packedGroup 6 0x47e08f89311266088a08fc00916621f9a07fc78b0f1a0e4a07bc4c912f1034e39e88b880f3030c29e839d12460214549406793da2cc44d78a290ab214fc0a24009801224c4499822280131e1403c800900cd02c65988a6516da00ac07b407980f200c4419840880f3066c0048b3100f202c406980bb071a0532069cb31001201e4058819b13ee015401585930b2228e44c4838d0de20a542298aff0f1210ec2dd811e816329942c986f080131e1405880088183199424140b1806220cc2044091837a06ac0b286b2801300241a1813f081611942c984ef11090026004819a8017068c13a897480130244778813f00aa03043cc8d1b0f22363408287ad0f02341c3038529001618944658759089e2cc422989891b4213d426582c31d6e3cbc2128f05103a206470d89190c061f5420b808f0c6a3c4479388f7082a28e46c687811a36113c598845313121b842348da11a0e1d6448c82191d6e2aac1f28f2f11963ec450b843b04b603fc5b68def0162183c2a1800910aa268c4cb85270d9a022404086d30e46376410389828183024409f8b31018202ec1c6814c818301540488a39084a3c147788d1b0f22363408287ad0f02341c3038529160637bc6fc8b6d0a86115c005862505861d646d0860d0872180c20b863510063cbc4658b311f6219ac21d824d1c3602040698f111e4e23dc20a80b1018105362c985910af213bc440828b14720a5406340c18cd61e34598853d007a10bc39789230e96205407686730366022436f892d0006176410c83da81632db42a18d8d1a361e040828d070c0e37bc6fc87590c1a10e4465808113a63a8c285853d007a10bc369874b102e376440a80ed0576022448781128123024456b85c708c6123c02a80c1088e02e4401811881232b5c2e38463091e0154598809108a62aac0a8819a8123066c2e3805516620534048812b100621a41c180b701762b14126898b0ce62684505853d007a02c40d5414d80aa2c0c5b685c708c6123c335878b0f1a10ec126814c82a300f429e843f08a20f94397874b03f2094407a860f0e12022426881db072905363358ad7166214f401e8923102a134440b81b30b661a042f1800310da08643b38704827f01e441980310811040e70381511c090086010801f135503e600b8019135501e607c807900ce1e1203cc785033603e4008807901f202e402a844710062b5c2e38463091e19ac08140798686157403c406793ee015441b8b6d1662047420e8aff0b622c1c01583590f12111c05c819b052a047c07a80670e961cf4547411f9662093423c86730f52215c2f089230c5617ea060c0b908c6171c24780c1095a1ca422f81e103be1d02060c4470172025c06080dd03c21d7a08cc66b0172108401e853d102e248c3a5874e820702e4210853d007a21043a5840481f3066c59887e701f1040623184cf125d03e63c283471662004402a81590f1603e408085b10c96040c01589f713121edc33f838d0d82063458189a30eb62db44a78279109606a43398a6d02ea1d5a081c55d00f103e6751803d0a7a248c6ec80f900b616c42ae842f05261e3c3ca877f13fa0cf4064836f01e9031e1c280c701921af203cc4630b8e16c429e805b085e0a4c491879500f21374064836f0d8d040659881e70f3e23642c640f996622b5c07c802b107e03dc5b640f99a0e18740dd88650f5a1e0468d8d8d0c0e14a4005862511961d646d084f509960b0c3f082b11d56225c3198f2f1e0a2cc47bf85c706f61d2c70d81bf0a2604643718f110c7218f40558b0304b6114c55580f481ef2c0c2298988815736345988fb116da37bc2a1811d15b2044a047c73910b611c2040c3c11d5901ee5198648808b170416e8202807f206c40c89928023011403d82db166e011403d855303320d8c0088215042e2f1401f89e500aa02ac346845b010207dc04788230b7e1a7412d804f046e21a418d848108821672055c0ab008a01ec008836300aa098c21785950af60e2c11e40ab808a004430d861481030884113889280f701141b18011042a085c165803f13ca10bc03d80510d0a0a1c42e8b2680f70114040801100f60154055825c81030d8c008803f00f6011410a8217059605fa03dc0450022185202ec6dd1671016e1a3842f007a14f44d888c5129500460228011058e291a008c36316da0114006803d007e1e14080853d085e03e40cc8b3304c6154c008805d00b60164040857b07120e1c07b8827142e01ec41540f99512142a022c363029a085410b803f1536279402a803d0a7a10bc08180450e4a03e43478685050e222442e8a4d164e23f421188f8808b2cdc08186550fce011444f878a808b040c36e8b3703360112081c14d00aa20dc217803f153614f401e8363029a085410b80550206198c240835b0d0a0c6c348828711120ab437288fd09b623c2081c13f029a00fc081825b00aa047c4db413f807e1a6c1b1814d00aa058c30d86550e4a1a3c342819712b604fc11141978c3605fc01e82e082c700fc0a68055106e058a0bfc0550c361a3c29e869b1512088c28b8adc82c71a6c59b80551606114c062892c82bb0394335415b849a10ea0a7c03d12460a4c2cc414d807e2db40814149868e10bc23987fd12f6054c1ad4147851a143a081c78b0fb61d4c21e4101807e1e2c54d89e5166e0b9c34d853d007a) (ReplayFast.packedGroup 6 0x1e2c3c685d102f61b744e7872507262c244c98a371156159439e803f0d6101063ae80258f0a009400583430136111c2fa86750ba2248412d817b033610ec0f880470aaa152c25f814d0326090407985b50a76203c1494025804a24c44998222804b002c2e8809b1662044c02083af05461b3c4c584310336286c12d817b052603242be84bf070a224c0128a290106056a064cb31022614f414980410336002c12d8159003203220adc04d08cd05662d8880f0b5d044e08989311266088a0a8c25b0d8e026c0d9822901fe1c4c121824908a210a20a2c34d01fe048c5d0860e8227066c217800b0136096c29e8923022603fc51c411396622aac229873b0f4616ba07fc6c70a1d01d60ae876e807f2fbc537403b8cd6011c410400b8f0a2db4598803b0016142c4fb86c100ea274436e845d129e1e2c3c68835072609e44cb89c1007d01d60058b6d166200ec08e807504ae00ac05c805313ee2bfc1a3841d0b62192c14a80510886066c07f884f02261cf4536853f039e1d2c0b2873282270cdc0f7824d02fa16cc3d485e080eb2db401d800b0a1627dc59886c1164e01e453e884f00562b344a7807481a7118c290400d801a2bba01dc00b089e014c15585570c5a0d1c23185c7099e2c744d684d9006e2c64182877b08ca06aa005cb31001627dc54d89010075032602381808157341c15b824715761da45b685431bde346c3c0808110aa1b4a03cc7db0f160e4a01dcb6d00162cc408e83470f2e16c4231864b0076125c1a3802b16621f6c3c5819b050a1d6c14a89170eae1e8c0ad86728077192c598879715aa0a4c01e842f070a0a540cd80891081002e1ec8b6d001600ec3ee8a03140a1b2c437867d10662af455786f90f86177201dc00b00f202ac0cd82930a7a111c1a189ad08321e5451c84630b6226c4044866b101e0eec1df829f02a600ec02380f709a210ec02c8ad504b20d8c26e8b4e815720cc367819b081209343c5878d0cfe0e4c2188b310082171c29e85b105260d1c2448a3908c60674407843b008e282203cc00b16da2cc456b87f70d1620cc3e28a9680171e145b6800b109201e4501852b04462ce434f8abd156e19843d385d680f3002c5b68b3100f2094c22e407980f2002c3ae8b310336231420e8343122e118c49180d30ebd01e63c2800b0c362db40a2406d8172111c2108113025601b407640679d5a3afc20d400b801602ac03c800b16da066c3c2842101720d0c59889ed0b8e1e1c50b80c3088e25f40338253049e09440a889ed15aa2cc400186c7025a0934076878b0b660224402886d0d6e152203cc07909920d0c25685c480f302e4223897d0f0a132403c801b008e04642db80c882a30d0c3c38447145205342aa854b0ab22ba4575853f0552025c0e78161035502ae0cd878515ae171c00580b9088e25f405541138186046415184e107a22342055c37b023101ee01e81d28017066c21784251a0e18740dd8d1b079e1eb43138e1b15c63cbc3a387811f223adc5b6854316623ec4782807b1efe0f8c005878500f63dfc2128d070c3a06ec68d83cf0f5a189c70d8ae31e5e1d1c3c08eb716da150c6f78b311f623c146c687591196181c6ec86050ed2274c30187d501021b4c3198ebf0c6a1b8c31e8f110156044a005cef11bb2378c3b486030faa023c20b8f110c6a3c9c31e88f70c8221fc7cc8fa9068e28e4286875b07c2081414c86051552274c2818ead0da6002a055cd8d1d6e2db42a18def1b4202ac046c85b146501ee2128d070c3a06ec68d83cf0f5a189c70d8ae31e5e1d1c3c08f911d6e2db42a18def16623ec478287851b1a36843ac88cb0c1a246442a80811bb2180c3ea86d30c663afc31a86e31e223c9c47b82c100f61e145b68ad5085e2cc44f686e9123a0b9c3fb899507560d1c51c882d0fd6253c1b880bb02d2285c29e81ce80f73bc413a88d306123e64323870b00f62112004cb310012023401888330d8616ca0a6c343088e1d42046c14d14c2023208fcb3107ea27dc36e8393089a265c50f408d80aa047c0ac868f029a2a6c004808d0686066c0a884210a7a1d6c49182930fb20c642618a2f055a223c11181bd0bfe239447f4159829a002408f872502a102360048b31011a1e343c5819b023e05340a880550f7a05641ac822316620b7c29e82a4811b015408f819b011a058a0bac03d0a69058e1a1803d0842281c46281d3039205d4314878f0d1e121c141831e811b047c0a6800902a21c9429e811f0f162cc43c6814d001200ac33b89f715ae1fdc5768af706b217343de819b007a108402a8a9b054a02343df86cd09e20c04111896b11fa058c34088b3013a25141e1869282a32cc45b68aff1092194c34c800502a2094c22e415182a2066a0bac2950d7905360a6878482c71ef433d407b8c9e149c03d41598daa19ec3878672829b053408f8055033616c4064c53d12460a4c264841d06860e14325878f14e2054433280c902ca2c9203bc53d12460a4c584841d06861e3c5388076829b047c004805502990546264813e829b24742e38463091e1b74598819b028a2db4392817b0dfa273c53f89930862132401e853d027e0c5c49181f904a609443548821045607ec33585550f721bb404983fd080e17d20a2c19b0b8e118c24786dd1662212430886730446000409fc421007a14f450580bd0ffd)))) (q (q (ReplayFast.packedGroup 6 0x2c42f580c502ae033c4a682f48077186c04d825b085e0d1c59b853d0b9a00ec05d80ff0336248a01dc03d0a7a03141d9873b008e252c0cd40098012118c016817b0a7a17fc2e6825b013600ec1ac84c901ee030c0e3856b042e17dc38e823f011216dc3f985db0bba05a41298833021e19b406a403b80da22f4016825b08c605ec2e6837b0a7a0d1c03b86230aee00ec30d85b900c210c4149866b1362203c1bc80470876066a01dc06d005a05ec03b86230aee085c231853d0b9a0dec12d88bd0526203c04188330d9e066c3c5808f00c200ec0d940838a7a118c149880f005a17fc2e6837b068e026c0bd86fd02a210bc05d80b711021f4c1a284530cea0314063819a80ef002401684630a7a17341bd825b07e2087c2d88293101e1c4c0d9866b008e10ec0cd406d801210f2017c78b011d00b63c2806d16da00b410880830b620a4c049806d005a00bc544800901060d6420c8795011214f44198b6d040e1fcc21e8193081603ea036c2930a7a2db4016802f166e01b43c581330d1220cc3678697129e1e34425865702aa26fc0f487f10f861b0423f87de80db2db40168211005e020c29e829300da001c2d8844701722c244be82cd0d9e19bc12683e7120d01b6344883315362b9406f402d805e020c016803d08320d645b6853d0b620a4c239864b052a01b454480a3012501b6584806d00ed028e02e831281270d6423982010126030c4724093817214f435389730d8e197c58d402d81062db401680b3117a2db404180b30f16024c056402d810614f414980b915322db4051802f000e045445e80ab015a1e2c2d8803d0832241c00186c7025a00b40fd824d096a1e340cd88170ce61ecc0aa88bf0f0624b2059ca4700ba094c0cd8a0b0c5102b62058b08815702e454c844704020a4c29e803d08322a2457282f5033604640fc83350666033c1ab8ae88147002421e40938ace1e32005c2cd001502361068f191e3625c44918817102a0f3400187b281071e1470d8d8d0fca2db40e887ad0c4e2b8c2128b37041e36843ac878b1e5e150c6f78eb700123f7c7d88f05011a2db40178083085e2a6c0cd89e5164e0d1c2a2825300b502367bf808d0422023c68d8ef10e862aec3b486030102105c78886351e4e18f447b887f0f3a3e14469827500ce274c6ec8ab0811b368470d87591b1a2cdc7978eb71e0a341c1238dd90c122ac430187d513a63ab40338ebf0c661b8c31a8f110c7a3c9c47b887f0f3a3e1446982751502186c68d8781011a0aca047ca1d0f1a0552041c53d166e1e2c4f2869b03da0b9c374822310da26543408989139a00f439181d4805f00bc3c2407b8a7a2a64322402f805e01ec5b68b37017e28e4049807b010600bc03d8b37147200f4572868916da02e405f844712fa19ac0cd86cf0d16267c259878b0f1a093429f81550d8e023a041c0c30336020a049c4630a7a0a4c2d8849712e6037404b80f6811f28a40038559052e27bc15e809d092501b616684ac805f01ec20e819b0012171c017807b033601b40618082805f0fe42318201052614f426485b10bde27244b98143017a004c13489bd0f6200bc1bf4083883a0d6423182930a7a16c42398269101e054a036c07b15ca066c1ac85c700d9020675b87d5011d01ee0048463166e3cbc6c687e50b8e2db475b8fdf1f623c146d081d10f5a189c21283f1168604a470d820f0c061f54040819b04a62064462805b166e03144ae807a8103024c75b8d8d0fca07443d686270012171c23183f1168604a43ea8b37041e180c70d84251b421e343c58f2f0eb22db42a18def1fbe3ec4782861b02aa346c2b687431a0e02ac04087810c663afc31a86e31e223c9c2768a811bb2020a049cef1011e105c78886351e4e13b413a805d1a361d0c094875916da150c6f78eb700ce02cc4e94083811a03c2012c05104ae17fc34283b8801700f429e8289149900260048977001500260128a610336002203cc4f702bd0026598802512d6240c3c5808300160024051807916622a6c04983430a7e248c2e687f509bd028e0058b31010600940158a1b068e25ac29f8a9b0f1627dc56b87f715da1734344811d1066248c05684df038219dc2ee81850e1a092c40880a304e2142440940b187622542041c19b001617340128b310012002c4fb8a9b010601e4049834312061e2c366896b14fa1e5c491811f09bd024e3cb8923068610743ad8077161202bc2ba82cd05a60dcc4768453055a0ffc4d981650cc901e65988797153627dc03c8b270f16066c2e685b10136024c05888a3114e288c4c540b1815e10bc1498908815f10bc0a7409386e623b42298af88107066c00580b10126009459887971246020c4fb8ad70fee2bb457b85cd001225ac3c5890300560d644128677015e032206ec0b901b903262ff802b003e2b5c598811d0f2e0a943928421007a2b7414b8289027e02f412986eb0d5208d40eb84d10d0217e2058c02516621e5c4918083015b00944fb8b3115ae1fdc5768af7001617343cb800912d6240c0158359104a19dc05680af8d9a29f41d18b7f138a0dca056c2a50e4a108401e86af01ca289a041c00b166200942e687970c3624740cd802b0bfe262456080b104b6026c026892308a60cbc11483ad007a220405680af062d010652a88e8807f205414d40259662002400580250082) (q (ReplayFast.packedGroup 6 0x2c043b8809301320a6c58a888081372db40bd85c904b60a8415386850e05020e0418b3700121f8c4e3851d14be088c3c5878d153a249c1f682970dc9026621781471051020e59b80090fc6271c04186db0021018e14b8a9c80bb018c4f2805d03d6018a02ecb6d0f1606642998b37007a014c164855300122c0421787711052024c17e829700ba025c20984790f9e28a43c68177049a0d34043889f1102183c09040978dc2227c24f40939062094c21789f3010e1ae2047c6dd13962cdc3c5878d113e2622031c009138e00f44f2808f00c62c2c3e78a9b0a3a1c641098341147a1d8a031c663085e00f40cc8895138e2db403f80ab042a05b45b685c902f6096c11d837d00c601543f484c311dd023e00489c7015a0daa031c54f050e0a340548062811b2cdc2d0878b113d020e52d88e9111a088a03ecb37026d00ce01982cd0a7a0a4c20c834f0b62118c4f18795091201643d884ad02ca0304255407996da37bc2a188fa80ef2db42e4817b0d0a08cc317806308fa015c065402996da1724014853d08c601e433340439b422b641228e051c0e040c528880d145900fe44a8a9b0f1623cc3ed832b113e0bfc3738b05044500ce1a7853d0b620a4c231880f01f500be4198009058e155c47186cf166e104c0bd8b6d0296155c02988330cde104c126819b044605dc21d8001036d003e1a787a48013003c5988033005e00240078043010600bc0048199001e2b6c0bc8033085e00f4297846102f617442a7846d16120dd403e8acb06b629a404c821d0eb6135c3b5866b007d010e0048077006600bc23b80428107273c36e854f08c217440cc817b12ae023431d875b04b61daa03bc009001e00cc01785d108c2123c2a7875f0136037412d8187123a286c5628144806729240078b31006600240c340338012003c019808f103d00ce019800f001206644bd802f0106174412d809b123a037401585ff00ed020e23085d1054613844ac4033801206644bd800f010600ca047cb3514d10236218841d0749020e36e8b350bf901de4c584310cc60cbc01e819912f626242298229016a1e844404033805e003c59a891d133617340158825131500be41e800f16622db4017800901060664299803d0e62024c0078009010601dc0cc85c708ea14cc398808f011a2474167834709ca10bc3e7854f04ce198c0cc8183052603342d980330189024e1a38a39029210bc17782eb0a221f3c12f408d8012003c03b81990106171c23a854f04ce14cc398808d016e00f40fc897b08ea00f4299842f052602cc4e480cd13fa0ce4384408d85d6079c562851108a625f43e78aa68107003c004801480ef01dc004818680ef003c08e8b6c808714b414988990085003e0078784805f2cdc03b400f805e05ec00484750b8e096c04d8663068e1cd403f868510ea06ac11f88c7001e1fcc2db8169098a176c04489f2805f00242a785c716da00bc04185ed016d020e0048b370dba02c401e85330332072c0508b1f0a9e099c59b85c70fce29a41a5817510ee1d4203bc0090a9e099c36e81990162186c02d402f887a0024017851d161100be00481990bce14cc5b685ed12f6025c0468f051c3637646c68d1b020a378c3b487e5045e189c57180831d6e1f541a886030a4e228431a854f04ce266c45e878107c6150c79784750b8e1d647ef802f1a0e18144e98ead0da601dc47b82c101922db4004854f04ce06644bd85ed0bce025c017813b0a3a06644bd85ed0bce025c2a782671336198c06788bd0a6600f423a842f052602fc4e48301017606e4084809281933e442478b470192234c31f8f7f15ca00f421780bf017603b425a8a170db103362d88a39138503266838b6d0a8637bc6c68e1b1e0a2a046d08a32810700240cc897b0bda179c04b8663019e14cc2e3854f010609fc164887b089e03241e3883b07890326004804f1336032406680cf8b1e13bc19740cd8556113c02980090a9e147419080bb12fa06644bd852f099a179c2f684750b8e21ec1d68b23076e042c04e8953039e04e412681650a4215340668135117e1e2c51882970f95032600485f3117a262c48f891b044502fe4c580c5127224ec4ae803703f6210205bc451122102ce29883548163212433940ad8cf20042055c07f085e0d6c59581aa81470cd42b840978b620d1c02d842f0526093c48b8b3f067a1442021c6850085023601e808c812714744be8a9b0ef606644bd852f17ee16c406b80930b621dec1488283095222140d580d90b060d82049c7570cd61d2c0d982531722048c0018511102e025c47e87b308de222c0a088ec810711d42a784cf00a6113c041408f801206642a788330812093427d8b350a661b3c23a80150e6e1cc43c5878d05aa0b3c1c9898900662572041c2c90b8e2a4422240779e0a196c78888b1083e1b8a036c03d0a7a04fc163842101c9018600f801d002e02e4510403b81f228a2016c3290a2100364718a28801300241a385570b8e1334006817710f6065433a882a80131e14004802d0f760a4c12d853d03360182004c02d0136096c2e68009166e00ec1a38293153614f4345819b006202c4030c6750b62118c4078943087500ee01680090076096c1a3842f0b621aec14a82930a7a118c4078925008e10ec0cd403b885e0a4c1a3803d166e1e2c54d853d0b9a026c01d83bd0982) (ReplayFast.packedGroup 6 0x4b424140a79fbe185a052cfdf0c31026e04484e681271b142c540918c6206ba021c45b008501de23a84b680eb1e145b740738bde112a037c5e7016501a63c58b6e80cf04bc098872680bb0024350805d058a088a02ec4210e4a14f401e82f7052e0024350842704450136096804701e9012654d8901149e23a2022c5ef17d2118c29e803d0402108405c85b1052619a400889c905ea0fcc0428a350722022c08581388027118c29e84210b620a4c00889db09ba0124009402780fe00342d885ff0ac2009a01fcb6d16160112008c2930b622c2429e80108067041c4354031817204ac043812300ca1eba017c41d0eb5009e50b825b033610ec01380470a1d009e0b3897f09c6128c0d540218a5e1074030834d01ae004c171401193b61ec2006c09b0066009c017800d0012008400882c7083a00cc364803e805f0034010802f0021009e54d8a9480232cdc019800d106600244aa86cf006216ca006c0210172026c01987850022002401382ed15ca00340108a89084200f4163853d0f16066c3c68223126a068434082530cba01d2008c0330012009c176800d00422a6c44a89551226271c11180110f1615cc2f883fb013a169a013c00900420034019841d004e01740288067007a0b1c026840f00222a6c44a88f30a7a25b2026c05d00421074019800d004e0144033803d058e0bf459b87850dba01a429f80a713be0be4196828704a6093c12880b10d0a16f402681b303361aa40b74069813600cc4f28b3712d1019e00483c904461b5c0de85ff06ca06aa02ec03301360024013802113ca2a2454d8949157e004453d85e90bde01aa013c00d0c2a003412d80210172107404d803300120174544853d007a066c4aa83fb0816015407282f90ad2009a006c02100c2019c00689ea80cf0084030841d013600cc5b6878b13ca0024544853d007a01743c6840b113e0f4c17b82f9052e1b9c34a80970b9501760048033112a2a6c00889c711d100ee59b8136806700ec01982f30011013603786eb01da017c11c403b966e0024010805d00e617240bd80b904b6108401e806900ee024c061803b08fa00cc3218ae503361e143c5878d04461d34198868101a2019c4f68593009a14fc3d5866b05020242049c0090076096c0bd85c90066190c53c804d13e210ca03bc05d10020082034c0690dd6187a039c07700ba008400480330e8a01cc033c5ef17d217a406180b900fe11f4049854b07021e143c5878d118e0cc410a806701a1024e061807f08fa018412d80b902f617243a6851f032a09f43928067021e06b456e407780e62cdc01980210186002402e85c90e8a02e453c85ef17d2096c0bd807f00c211f402689f10f0a066c3c6874d0662152c068838100ce085446340738042200402ec02100e601dc004803316da017203bc40b161101ce004803316da1d1421e405d91aa0172019c021083a0d3c01980510aae01cc0498b6d01522db40cd825b00ed024e0108211005d01ce010803300c227ac006c557058e00b40064033801200cc0bd825b166e024c03f8021018611f4367878b015a20cc2e489c708f21e34018889f13261bcc10380a50e7a02dc043807281571b3c004878d011901ce03989e0814b1b3c00489c7069e0e844748223055a1be42c084f8809b15640cd88930e9a013423e40938012026c0108033166e018405c89c7083a030c055807f08fa096c0bd85c90f0a02dc39e89eb0ab203f429f8a17039e024c2e182ad014902de03f847d04b605ec2e489eb0e9902b6004814b0d9e20cc04d89c7166e1e2c34b878d044600c444f84bb111a264c37488ef031e1bcc4d48b3d040d00ce5b6800909a600843c280ad0dbe01741008032815b2db43c280210012134c100834f083a1e54044889d00ba00ce03585ef006501763c5805c8157008423f834f083a17fc5098a0f0b621e5429e847313620a4c044880f1636280425a84ea815311ec153406b869e2c2429e847307aa0b343d884ad00d502860cc825b0731026e010827681332db458585c1150d004633c801080432cdc01080090fc61e2c02ec78d00b902063b0892b01021d82041c24d07d10206493822280bb227c38381ae808707bc1bb817d049a149201dcb6d02f603ba010c021007607ac5b6403b804201743c28d8d0fca07443d687c703361d643c680090f16227c6d08df116da2cdc75183df1d6e271c18187e30fce00ec52e89891a0e088c25d8d1b11963bc421880bb167622343c0825b05722a6470d82bf1bb21f840df8eab0102010c20b86d31df623047898a630c72020c7ef85d30ba205ec0498a1701b61cf4449874d009a165a049c82b03e61cf4512406780fe202a010c78d0f160024368878b001200ec02e87851b1a1f940e887ad0eb236846838247157614a400484d31fbe150c7518dd904aa132c2858ef107be1f8420b8dd90f02341c3c5878d113e1e146c6819b1b421d6459b8eb7138e1f8c3f38aab044612ec68d8a99111a2a7457a82b11c36274c23880671df23c4c5318639010623045288ad91d9626ac0108def0e7a096c188856881073cbc59b8fb109da2864593403b966e1f5a010c02100750176331805d0a9e11d40cc808300a6026c04182c90a662cdc01e800914be1e2c3c6889f01261b3c45788a5062e088c46d88ce8127020c59b87cf00a60b24299803d0332))) (q (ReplayFast.packedGroup 6 0x28a00ac4210402144451d833d06720bc412781dc802314f4248400f84b61bdc36381b302e61d7c15683a90e7a2894581400388c600240088b3700061d8449589270445000e0078025000500460018615001d000e00780030022002416d808e80230034007850b00060064004830f00362cdc2d88347002200540308080802b2cdc00186dd16da066c00c8009001a16c43c28069001e19ac0d980291256052c00a808080372cdc004813d0125000e3c2800f001a006c297804f000616c400f801101ae0c6a001c00d0f0a003c00d82db0a1606642a98009166e173c00c8b6d1616014c2c3897b0b620d3401186df017622fc0018017003a009c59b80870c1e249c1114027824a00ac045835306d20c8a011c785001e006c16d850b00122cdc2e7806f0b622c442188023002e007405a8347004d000e00c800916da2c2c0d980030446249c3c1804d115206d2013c0870a5e066402988bb07d60a2c03283dd07ae0b640b281cf03fa11541308868804706644bd87570cd6020c339401b801a16c43c280190012066c01186df0052009c00d82911249009e1a38009001a1e1400c85b1001e066c01186df00520d340298027089e00aa013c009001a1e1400c85b1001e142c0cd80230dbe00a41a68b6d117e02ec3708053161606cc001844f024200fc126878b125a1bec013402b917e02ec5b68b0b02420494126809d1376149414b8765012d009e44f882e8047066c00780230b6200ac01180090f0a0034007850b166e2c440cd8b6d0b62014c00c8b0b02ce07dc491878b0f1a227c4c4845300521a8c04d8043004e1fcc1a38431070e219c246858503ca2242015c02b00360a44492402b868e1e140048b371622014c01584310eb500ae3ab866b0ce6093421d40298f1a116401440278bbe00d40be824d1545008e3c2800d001e2cdc2d8805316da0064004844901720d3c0188011004e1b3c09e814b033611640148022804f00343c285b1069e004400c800916da003c2248053017200fc018850b1616066c01389870dc21b7c45f802903660d340018121049a24b437d882e80532cdc491853f14da1e2c39e8091013e1afa013c00d069e003c22480310f0a16c4008866b01722cdc029802300121e2c3c6889f001a003c2d88019002a1164048829709c612a2011c34d0eae27d409040158f0a248c29b8167069e080405c8051083a16c4029801900122c2c0de889d0d46026c1b280430f5e03b41c381ab0ab61fec246816b023500461488032801f00640048895138e2a6c4788b3700221b742b7800f12522bf43cb89f7033607d42268ac9031e008c5688acd002a25ac33b819116fd003e0048011166e009c00880230bfe17242d880190012255402a800f0b46102c10b868f08ca06aa013c7e70fc6249c11140238dba2cdc3c28b6d0162066c02d40118032002444a89c7153623c44aa8055166e003400889290f2e2aac01584970ac20d3407a825b0045004600c800912aa004433c8b37001200644aa80450fc61e142978199112a271c54d88f1004e002400c8955008a271c59b80370f1610c40358434804f02bc00b80b2802300640048785001a00a4017807f001a107405c80110156009a035cb110dc2227a022c785001a19e4010402f8032002444a89c7153623c44aa8785001a00a402a802301720d3c20e800d0b62006426383f9008a0fec05588fd0062048428880bf071d00a659b87e315361e2c44a89c711e21e34111889f08b22a8441c84990a7e12e40d2818a80471e14100801900120934130809900d50066231801904122cdc05687850032002401189290bca155c5b680690201008e00c802304122db2011c009015a006436e884900a62cdc0cd8785016200342b085570d1602043cd841d069e1d5c0628070802b16c41a7801500ee1de200cc009015a272c00c8929086a2cd43c2800d0fce113401188330b4a066c3798b09052614f401e84031516038c2d84023801200644948b35015a11343f389cb086a1b743c2800d0b620d3c017806916da17fc01180bd00020a2c1c380890dea088a011cb6d02f607ec1a7819b118a094c35488210f1a00a40f8802300aa1cf407683cb01120e9c2ac40698dba02c40cd88c4805f02b400c8b35001224a43f3800d069e16c4017853d0c89006600c800d001202b44e586dd166e0d1c1358b6d12c2085c05580690f1a004445a4019818202b400c81fb021a044421d819a803303040568189166e07ec00c800d0ac216c436e834d008e26bc07680b1010a2db4050825b08750316207843c80e3021c03880ec818302b459b80091396030405c8aab0fc6249c11140c1801a16c403d401d803a2ab205fcab5176e06b40d88a7501ce120c04284a3095902de00e801f00c21f42050c4ad035a069c250408d8aae034c227897d090500de3c28199001a14bc59b8009011a00843f189c70ac202cc0018017014200dc0fd8b6d102a02dc31080890bb21fb43f7871f14b502ce006878500421a0c2b080090166249c11140218d0614bc0cc85610b6217cc0108778811b1b3c3c6808c815b1e140068561052610bc2d88009068e1d6c14a89b1015a031c0cd40b7966e00244e385b30f161e344f5824d0876015402381b31452070c39e88eb0742172c1b6402b931200aa059cb370fa102b623185c707360e7c1cb848b0246) (q (ReplayFast.packedGroup 5 0x199410580130ed9002e0d5832f00b2002a009c3a912f9003600180090f0a0014006846305e60082007c3a901c1002e2d8859e800f066429140058006003c30d8003001e001402e807500060024231800f04f6002c00286dd166e001c01c80510aae004c00180090076003a009c9eb00da094c05885c90d0a1aa428c400780ea00140bd80030012003c13d800b007a14f421086a113961b7459b891304e611344ce878b13d61e341118923111a17fc1008725017a19dc56e86af01d60a5c1298673153a1aa442680410ee6015419d86ef112607cc0f1855503f900160018009001e09ec21089cb0dba2cdc5b6878510921a940cd807d0ce614f401e8a070172043c49a87ff0e36102c20187b1000a0a3c02a865311ce001c23187050b361292008c12b166e244c1798a8d14ba268429e803d01da017c09183150619003e0078017166e00240018913138e0bcc05b400f8012000c006800f0022185459b891312aa271c44a8a9b0f1601541e984a7002620dc2578a5d0fc62a143708049133a2a8413781910cb210ac1364011800600245b6800f001a118c00a8b371226271c3c58aab002614f401e802d0022120c2d685a9003212bc52e8a85084e206414b893f142100662ab80530892108403982c70d5e0c94193855e802b003c0048b0b166e000c48989c7112a1e2c1e9895f002614f401e8695002a000c00489131616271c44a895f07a6004c34a803d0a7a2354210878d05ea1164031401594ba2a144d0849b084d004e1628432801f118c009825b02f61724007855701521d5415084d9012a12b4025400f8012000c59b8013138e244c2318aab001d004e001800912262cdc4e38aab002600b404640139a361e443c28d8d020a1eb4313800d1bb2378c03c83511bde37e45b685430f02002400182f31a0e182c21c8603138e244c59b8aab11aa118c1f18f911f6214e47bf8eb70faa006c006853d08c6004c02384831391004e3c2800d0012000c1798013001a002400182f3138e244c59b8aab0a7a118c00c8555002a16c4008401980e6005424189c880270064130801280373cbc54684af14ba3a8c3708eab11ea3afc319801b0dc618dc31e8e1b0c82274c0538299014a14347d489dd11ee16240e680f90b6201ea00dce1b11ad0066006800b0842030c1008009138e000c4898b3715560bcc01e8463003604b400885a900ce01cc00682010012271c0018913166e2aac1798463002216a400c401b8242049c07683f700ae12b408b4019801a120c210803d0a7a000c44981710366006c12984b50ac600643fd401b807a14f424181b304ca0a3c50880890e5603a43a4401983fa) (ReplayFast.packedGroup 3 0x16d62da45b780050002000c30d846b000d0006002800300161e14297819912462cdc0048913138e2a3452e8aab134200f4008800b0012000c00280010f0a0bcc59b8a8d122629744d089c7155614bc0cc83d31532053a005c0050a5e17cc39882d0800300143c2852f0332248c00180091226118c000854f0a3e13841a6819f166e271c555800e80031e2c006800900060bcc59b8785095e2db446a86e111ea244c52e89a108c6271c5558a850002002a008c0110961002e00286630a5e066449180090b8e0dec1a680ed001614bc0cc816502ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080084000004480000000000000800a000a0200004102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080084000004480000000000000800a000a0200004102000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080084000004480000000000000800a000a0200004102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 58, 77, 85, 87, 101, 103, 115, 171, 174, 178, 202, 207, 219, 235] 0x800080084000004480000000000000800a000a0200004102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
