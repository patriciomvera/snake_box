import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x103153) (leaf 0xb7d68236)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x10a177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842e821) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x130830))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4581300)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x10d197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x123816)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842f85d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ce35c63847)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722d459835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021f42e83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc658523e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5d64234)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a3144684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a236)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f637c6d89b)) (.fork (leaf 0x2022043c871) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10ea1b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f80e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121fb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xce19431823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10f1c5)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109159) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xb6d66234)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x108153) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122894)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10d1b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac4582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45788f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x110197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c470881)) (.fork (leaf 0x15a29451825) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a23346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x101177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6565234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x10a169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x112a23) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1111b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f88e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x10e1a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5563234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x15a2a452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x108177) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11b806)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x820fc1e83b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c628f88e70a5f243c175452d860a0b92295c6a3133e1a12294c70d16861c1a293c13b027a0ba2292ca39145e1382291c8a711560b9a28fcaa111c609ec473451d86de0dac172451586e60dc417244fd897e1262274c401080a22944af44cf86a20d5c17444cb9e923d621cec39d1b0d13261ce8d84898f0e746c144c3873a360225cc39d1afd046e08d8c9c896b046c64d44b182363262243c11b192d121608d8c94864b0c946474465864a3232231c3251915117e1928c8888bb0c946434331866231c221dc33118dd10e61988c6c88270cc46354411866231a2207c399181510361cc8c0888170e646034409873230121fbc16117d10e461c88bd887eb0e445eb439387262f2a1cdc39317910d0e5dd839b06862eb21f9c39b17510f9e549869087c32a4c2e940a1952a02821efc2ff09310f6654c804501f90f5625f83cf8d3a1c2a1e6c70f0d1a1b92035c06b05c90f1617785c5116616ea1d3cd991092366a1cecd7b000235f21cac7ab0f5a1ebc3d882eb1136227c557438f85461a9c3cf438b810601e21baca9d065600b4199433198ca0bc4633432599061aa4642432198e62b8c63a431f993e1b1c650411b99220bd4649410f821e30ea005c00b189630ec18f800b06fe0e64625811b17f6302c60e800b189a30cc613431f981e2b6c608411b98762fc45688bf280170e7408d8399181a0dfc5ff839517de0e445ef832506420cc41ba838b063e002c7ab8f5516dd002e0058b7c863f0c7c5c5438b87162e521bac37517450cc61988bb286430c845e14325871e2f4208dc39906fe05841c883931842308c6078c1118162fec5fe8bf117d62f645e5811b06860c945d58bad174e2e6c0b38b9882372eec08d8bb4873b30dc613439b87362e5c1768b9887370c945cd439998020bcc601437f82c20e545f6416187320e6c1bf8343064a2ef45df8bb717562eb45d38b9b02c22e621cdc39317990e661c88bda872b0e541c9838f179d0e561c88bdc87272f140018bc687232f4c1778bd4871f0c841bf8bc086430cc41908bb086630dd41988ba086eb0e2c1ba8b9287170e2c1c78f551ea62db21c7c00b16f50e2e18f8b8886ff0c841a18bae86430cc41908b9e86630dd41988b9086eb0dd41bf8f531ea22daa1bfc00b16f10dd618f8b8686870c841928b9c86430cc41908b8e86630cc41a18f511e9e2da21a1c00b16ed0cc618f8b84864b0c845c6832506623d347a58b648663002c5b94325863e2e02190c321064a3d3c7a68b66864b002c5ba432197060c7e54a8b7e80172a445b8400980122c8c005431b80122c84005430380122c7c00542f980122c7400542f780122c4c005400780122c0c0054005800a2afc00342f5800a2af400342f3800a2aec0034003800a2ae4003400180022adc00142f180022ad400142ef80022acc00142ed80022ac400142eb952e2a4c55542e9952a2a4455442e795262a5c55342e595222a5455242e380162a3c00442e180162a3400442df80162a2c00442dd80162a2400442bb80162a1400442b980162a0c00442b780162a0400442b594ee002a159ca5900150abe4fa800a855b27b400542ab90ba001a154c85b000d0a1642c80068507215c003427b90aa001a135c853000d09a6428800684cb213c0034261909a001a12dc84b000d095e4138002849f208c001422f903a000a116c817001508ae40a800a8453204400542278d7a001a112c6bb000d088e35c800684331adc00342118d6a001a104c6b1000d07ee357800683f31ab400341f78d56001a0fac681000507ce33c800283e3181c00341ef8c02001a0f5c5ff000d079e2fd8006838f17e400341b98bee001a0dbc5f5000d06d62db8002835716cc001419d8b5e000a0c9c5ad000506362d580028317169c00341898b46001a0c3c5a1000d06162cf80068307166c00341818b32001a0bfc597000d05f62ca800682f715bc00141778ada000a0b9c56b000505be2b4800282cf159c00141618aca000a0adc0070ac600120acc0070ac200120abc0070abe00120aac0070aba00120a9c0070ab600120a8c0070ab200120a7c0030aa600020a6c0030aa200020a5c0030a9e00020a4c0030a9a00020a3c0030a960002095c0030a920002093c0090a8e002a090c53d0011047e2988008823b14bc004410d8a5a0022085c529001103e6265800881ef132400440f588260022078c40d001103b6205800881b70bdc00240cb85ea001205dc2f3000902e61788004816f0bbc00240b585da0012059c2eb000902c61748004815f0b9c00240ad85ca0012055c2bb000102a615c8000814b0adc000409f856a000204ac2af0011024e155800881230aa40044077831a001203ac18b000901ce0c4800480e3061c002406f83060012035c15b000101a60ac800080cf02ec002406581720012031c0b70009018605a800480bf02cc002405d8162001202dc0af0009012e0568004809302ac002404781520012020c077000100e60398000806f01c4000403580de0002017c06b000900b603380048057018c002402980b60012013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1374551458785de16ea2a1c0090a8510e638a89d70dc5102e5aa888e808b01142c38a9c872710e41c98c5918a2313c0a18a988727102c54c8c2718560e4c063cc0f018e304237ec1bf0df70a6c13c46f99c7e186c72046f7861a0c4c17246f5954629143a0866a8aa30b6c2a846f392b22d544af46f199a21c5c66946ef88460b92375c0090a850f3e38783ce83f314a40fc871305d51ba64908927155d1a3e3478bb889eb13d478e46db89ea3c6a205c40b188919ee33d8be48ce719cc5fa46d9911a2a7236ac20315ca081a35ec16900ee081235dcded06b237ba35ccd230f66349235bce3f1222390235acd230f723492359c315061e256a358cd610546357a357cd311a46349457e44bf897e2a7a197ca9d06662b0419746ad892e2c342474669953e0bf420086688d5724344848aae8ba31744354ca99020a2b040804695943e22a455046918bd615922b9c57b11151036143826e87ef07840ef82e487331a9c381437f833209ba1a5c16d0c750cc61da891115410c961a58a9e8643107c251844c82c30bb42b9411b8d3e1eb43d0410f916622bc17341099bda0da46f740e592ba2d644ac400b86421a4408d832507223204198840d07ee002c0b0837f073231846278c63181e309c0848c0f189e2f840728a9882132fa45fe810f181e313c0848bf0821f302c5fc8c09183e30cc0878c4687ef0fdc60c8c27185d1036613840d186631240058c628d230c7c6554321997a32ec348832119591a461c88c7d08ca12d421dc31f19510e4621d8691081631241c8840d18691a4662f840b188630ec62e8c5115be313a205c391185e309a1c9c34318290e461a183f718350d0e20586910d2a0e441c9868f06851a5633d8be68d2319cc5fb468f976a01645db468b9ada001c6b746839b4e00146d446819b6a0c546db467f9cf6263473c45079dda129c77744f58a0e3c6427a8f168a0f141c551467d9e720c6c79d440f9e8200247a1440d87ee307c207867306fe2fea1fbc40d0cfa19ec1fb467d8ce62fe233dcbe11532023c5f14679846a080c0438a988cef1a9c3fe87a48ceb348c1248d248ce72fc42f68bf28aef1a9c3fe85768ce32a8c5108a231192028a337c2f305d119b634e870888f33b3423c8ece8ab3156417341f98e0607e4383466b954628645ad8a2087bf12dc1ef44df89be2a8a334ca9f099e0ba4028856e8ccf0f6c54e46658382070c1724661953a0ccc1ba8455089a032c33046638a4e00fc07f466180e60ba232fc49f09522ab232ec52705d200fc083465b838601e232cc4a508421132238c47108e60ba232bc0c9019a0b92328c437086a0b92327ca9f06962b141a7464d9132228c1754315862a2a7a196c4cf0659192e137827916021f82324c8e3154115f6482857d11f5191611a82e88c87023407e4641924a24a4175463f92c22cf44b1463d8e3e2aba31dc201158e081231cc497161e124202cc059153d18de21284908c6b04dc17580050a4d18ce3948727155d15c646585708c631cfc39e862f90c20b9a315c8c90c5518b635182e68c5721844ad45079e2e3c642838a31154118763dd87b5155d186e48f891905d5186628283a08c2f271c4e68aae8c2b164450c403380662a621a4c349153d184e66b8cec8473348c11c8d248c2320bc474460f90620baa306c8470c17241459988fe8c1310ac25b848e8c0f23ac550460593d217f22bcc41f0af1180e4828b351205180640385e50e8e16622ffc6a10f3911fe23f8aac8bfb123c58a84928b6b12dc2da43d5897a0f522fdcf0105f23c0a2fccaf904dd15f60f3857c8bef3b3476789d313aa0baa2fac2eb106223aa2f9c98b0aa517c6403880b026117be56781308bb728745a78a228baf384471345d59d0e0bdc74445c79e46171a2e9c29f0261173e58884e08b9b107c26e45c9953e12f41a4430386063cb22e3c3031e55170e36086a30ac517065338a7c8b5f10642d745bd953a0a0c15488888b7309c457b826c8b6f2a7412d8261111116d620b848e8b672a7c25b834a8b632a7c25e834a8b5f2a8c28985788b2f293c2cb45ad8d861fe42d5c7110e15169e3888715155d11d676684751d9d141e78b85071e31169648d8aae86073c9c1818f288b472184464882b1051168635389b88b3f201c2cc459d8e9a1d2c173459b8a8a28622ccca450b2f1a9c3ce4591918a16422cac8bd0aca291c2b387a303f60baa051c7470e860b9a00cc0190145164e0ec826c8b23230c173458f93b6107c24845858e062d1438245838dbe2d1436e457f88a22c242294579954607142bc457d85560baa298c531154115e627984e08aef1d04522879c8ae32324173456f953e0d345858348869b0d3454f456d8e822a8a299c3030a650c0614f8276814317b405042fb86020bec172456b889a1154039847105d114b6184852c8ad3160438986e68acf23ec13289008acb291c3ce456385e21ce434486848ac328bc50d455f95320a0404081008abb1c8c393852e8ab70a040e682728ab31a8c3814557837e09da2aac84711f5154e4818b531201154652188a911f5153e360852a8a9b298451689d914f5152e5178a33074115265518a2116c228722a3ca99011a0a040804545933a267c173454183be0694136453f94862a8a29ec98713122aba297c90b0a5d14e64b68967155d14de1bb837905c9) (ReplayFast.packedGroup 6 0x223e27b84dc911b179c2c3488b834212f424748898966127424c429384fa0a4c13948798d4e17ac527879c90ef1a7c3d248678fca219636187e08d9f1b3c36682e690bf1b44248485d832a0b9242dc29904f121662bd816090af0a0406881bf04f121562488aef09311bbe21086ee8c872a64146864290a70b0c15e4851954213dc04283a0909f0b1c15e4431886610c4172484d811a0e82425c4a30c6d210601e81a30ea920fe30f858687df0fbc4bf8aa090670c5c18c82e487d720cc4b883eb154120ce4bb8a9c84af093c12b89b885a30b444198a9c907b2a844b586488fe7091c0fe454d8946105c1ef435991320d6454e431b92e60c6c3f9854c90772a640828ac901fd125625182ff092920e60448100906f3aa476148359d523af2263ce9b1cde131a415ce451cb11ed670d8e348f33386c71747979be638221d3c3a71bb91e4e6e48ddc8d1737246f146818d161a023c6cd291a791e2e6948d428f1314d4689469399fa344a341ccfd1a3112162428cec897332c4664431f863e330a231ccb11985102620487b51be910261d386831bbd0e9e1d3840908c612e46c843a7874e372a204c67d08121e646aa467d8cc61e5c69f46638bf61e4c69545fb8a6a1e3468a45358a6a1e2c67f4535890a1e24677448588ba121466c445d863e1174662438b85de004c28a838a863f104418f8cb28a0f007c00e8a99018a198a018c00f001a0bb402a82fb006113163f9831b12f6276451b8a7a880f27ac34943f393d627821dec4070779029e20380a6837b13140de424d8a6a09321a1c343187e0fcc33e8c5688230d0c20885fb188113d628384f48d1f1a3c27a47c78a0e1f1a414c68f0f8d209e7658edc904b3b2476e48239d963b6a410cec91db5207e7518eb6903b3a8c75a481b9cca19ca40cce3b1ca5205e71e8e50902b38ec72848139c2238a2408cde91bfd203e6f58e009017130c6ea439d9a920e723fbcd4b07391fd66908d348fe3347c69a47ef9a4234da3f6ccf51a111fa667b8d0a8017002c67247e78016338a1a1c7e70686305a3f3cc131859103e798840e896b3cbc20744659e623cd221dcf2f1e690e461c88ccc87eb0e44665400b8722002c667439387ea32d21c8c7e7087612d42328393072231fa3f3c3f519711f561fa8cb6881f3ccc20743039e4a0c0a27acf1509e91f1e78984f48db73c4436d47bb9e1e1b6a283ceeb0a0d1a3e77485068cff3b94347467b9dc219ea339ce770ce5132673a84c88bab39cc2ea867f1d0117562ea8e8e8f6b376c341c3a71b8d130e6cb84c28963365425844879b26121a340cd8f08c50e9e25c86810d0636341d38d9c8d071a0c6d546818d0236e21cecd5d0739117e6ad845e8d63356422f44139aae104a345cd53081112e63cc84b90d1635443588d628d171a2c6b847999a761e5e69387939a221e3667d878b99d61e2666a84859982117618f8cae882331541f9431f8cfa0c7c242845d18ee314c208431f863e328a33ecc3d0bf7304c614439b974e0e6a265cba50735103e265840f0cfa3cfa207c40f1e8d132e26585fb0cfa3cf22fdc40f1e89141e2fd8eff0a0e3bd22fdc5fb1e111a3e3478efd0a0e3bca347c5fb1e0d19ee33d8efb0a0e3bc233dc5fb1e0919ce339867f1d0919ce2ea8e928993132433f8e828993175474844c7898e19fc73f44c78baa3a32261c4c3098e0e9c6d244c78d0636ca261c6811b8112c625884c3074e368a261c6831b6112c63408dbe890f121c25883a71b4112c63418dae890f1a046de446388c6121c1d38d9e890f1a0c6d644638d0236ea1cec39d08c61ac46b544638d1635e222fc4c908be1ac46b4445f8d1635da209c4c708261ac46b344138d1635d2204c4c308121ac46b244098d1635ca1fac3f509620e4c63d846287eb0c7c65343f387e6121c22f841318f10fce18f8ca487371024339867b07ea0e6c1f9868e8f0b011454c47839dee12fc77c46959cd639a434a8e6907d639aa34ac971154110162028a9e8c6b17ac2f685e30c6918f648689090c7a14ba32dc4f30a12141434a406b892612640d3806a82eb0bbc04e865a82bb0bc40cf817502b91e0613f816b04091dfe0cc840c8b770bbc2df85ba8cdb1c3c336407985de020403c477d85de02fc04e80788b4700042d145c1801217023bdc2ff153d0e3e14d838e8aaf0a042ab452b85e214aa2a7c2f10a9d102e1418a9d0552102c2de43c58c4e1cd41e2477992b62cec4b1477184de2bb413945ef8bde04d22e1c99f0b8502f617980bc89c3138455144db89b62a8a271c4e31545001e003881a87430e84550476d800220a217cc2f913ed1da6002885e8a770c6c29d410182022a623b2c8e915411d8e4728aa0857b000415e476191ce2a822d4c0030b511d7e17b899a8ebb224c54e475b91222a723acc2f102b90e7e1cf8aa087470e8c55043a5874a2a821d4c3a91541105617b84148d7f0bd435f475785de01e207dc0fb153104160828a9881fb03f454c40ff81fe2a62081c10315310cae1958a9c8eab0bb401844cd85f21332036c00300d91a1617886848563001c1584347868e2a7a199c33315391d4e4448a9c8ea3222c54e474f863629ea3a4c88f15390d3e1a78a9e8e5b0d1454f4729943a2a8a393ca2115451c8e0048a7c8e3f2864551471d94462a8a382ca1f15451c0650d8aa289bb))) (q (q (ReplayFast.packedGroup 6 0x25d617286570ea911fe4ba892d05d511e67668ecf08f211fa53cc54514f10cb654e84a306592b4e05f80c105c92a5624082e913a62a52568c3e515592b3e52e8eb0959b18ac4ad88630b392b2e58283a4892b12f424a4ac98c52189c1734ac795420b3455d483d811a023c41e4ac3825a2b4c0974ac18bda23ea55fca471449270e25f84b71486270a55ec2ff153d2aee55083a915920e8a55cc7ff0f39172602b85c8956f270c5a189bc956b01442f74ab3954224ac2dd408f811e2a62558c00305d12aae1a4834d097e21244dc4aa98e6e28bc5124aa78e822914512432d953a0bfc19642d1905e0b441908a9c954b014409a4a9b807e27da308caa112d6184254bc16503fd2a5600182ea952717b42bb4a91953a0b3c3304a8f908e1db2546c28d03fd2a2e0b2844c95130fa45394a8786ca2ab2542c29103fd2a0e4b98526950300fc1744a7f85ce151442388610ed929f615187a4856304fc1584a7b80ae16c253cca43144901260988049025929de3148570850b1d740c3828505d52236310888c94eb291438f454b859e152a539ca9d059e128c195467195462914338497383fe01c4101481b827e0504556417182e21d623eac0db05d11e1640088668b9b2a8c27885cc8b372a8c522859a8f0713cc190441182861042265c4f707410efe1f58405077e258a18fc4cb197e2a644b98c27063e1bc4309468f8f061a3a34ac6951035131e3c28695098d19ee3c1867a8bab1a542ea468189961f52331c8ed0d01121e47684868737132c1cd86631a8512c647684b0901723b440543f589960fd21c9c4cb07250e462658390874f0e6c26588ed074d1e26265839b0f1117ee265839b0bf510261cd84cb11da10247044a718736132c18f467d89960e6c33e4a6f8736132c3318d3c890b132c1cd848488bb132c1cd845c8823132c1cd84108687132c1cd83428a6b132c1cd85351a311fb600587ec8fd3002c3f448298f0620a227ac78309e91f1e3c187c68cff1e0c33f481f8f0a207a40ec7851039132634a84c88ce71a54733867294bf1e1474f4a5d8f0a3a82169c2d105a62a8252dc1790eb1296614d855694af0ba423882cd089d29060d281a705c928fe39e873f0ffa1a9c12b82e70d9e05dc1cc4a3b8ec62d443b04a39816e0ba2519c4bd0346123a518cd23048e3492514caa1011a14141cf4a23948e28862f188fe943f0a043b84a1d948a1a9c3d24a1b83420a6614c82748373243c0dc890094330a6c0618272942f0e6c265845d0de2184a1a9c35306aa2ab2507c86313f725ac4ad49f7953203fc5638102840f021c11a82068c872a6402183e90c8525de282897693eb376454f8dfb1bfa27ce35d8de11b86373247cc4f3039a18ea47ac79f16921e723f3c08d1531002e26587e711ea32fc0d989f3001523d61fa800a836706cc65647859d2a109474b44cb98e605b463a439b87361e1426548ed91da23e4550469595321a5447a8a9c93e70e4c1c8489b91362a822f2c6210bca161a481c0c3053e240a0cbc0c3032e00ea4f8c199096e126a4f7c6230b1a2162027c04f00661d524f6c3e307da2ab20a1cc510286313a4d3c9a7138127ae0c9816705cd278e310862305cd238e55088e31539248654e896b124100ee02a803a93c309ec12d890493bf0a141308904807700ec3aa49db83420a7c2dc49c9858e26fa135c6d904d61d424dfc2d9057926ce142826111fd26b606d83b905d1269e13489b8934b139c272499b850e066413849998332129424849978e1e1a6c3864995948a0ad243bc8770eb9264e5218966931b17ac3d4498586be0ba24c1c51309c90266387868d079a2ca4373407b813201ea4c0c49d1559236614c88d892ff1c3c175497d8bd623ea4bcced71db211d475c8ec0905b20b43b64977811a24d24bacd230f7a34921a1cc27068503f602280fc92e7132c022839a92df37346f0402b820200ac07e41b399a206cc669463d8c7a1d7c55749678a5e182c2a988450bc20baa112c69d13820894385495d921e178448049519d5a3b024a6c7c105d524fe21d84b483030e6435381808e4333443908cd2927733e468049398d361e94111870a926b05ac0ff493389e61392496cd230f823492320ce3f0c823902495c1e7036e1d82494c1f103d61d82493c16b08a507ee3d181fb0f3907be30381ef0c91249614a82a108d92486168818686170c4418582e483ab07540eb82e4923707240e582e4922f2a742c089db1159240e143818f04e123e66c482d31b1523d673483ef1cd523b66c482d11b1511be2f1890103e21e8a236c46f08d923ae48281e711f523a6144827d1559239e343868491cb291c2f5869103f61e8a0c0c1810e15237e3d588de91c720c43ae82850c0d21de594875a856b1eb443b422d845a0ad455748e18d0a0b9a46fc7b1155d237671b8e4c8317062c0c1870c80f701ec3ab48db861e222a46cc1a104d9233625b849885b70b6c15e48cb8a5e24022c9c29b0b25061636f81850dc9232659f86e0918b1c4c37048b986620ba2236c46d155922de3d782ea916b1b0436282e6915f340468b48ad8db22d443a448a38b8a161a2bac5810db2062c37041618aea058244fc69b0f5a1e922fac22704121e920c3c751030e1d722e5caa10a6214bc2e585f4913714bc17588310ec922660cc8893894a18e2448caa3039a) (ReplayFast.packedGroup 6 0x14175478594da1cdc3c24871810e041a0c9c871032601645d280a90156128c24c84bf07321ff443ac0c3175921c63638bae8327064c268809f0156128c2d483208f0712dc23546ff880a1cb4244828115551bb62978b6f0bc6154a369c321094616a2316c233040916a603984548a5b1b1c31c422d85221b820c9c017015600542968a9f1756133c05280a90b660c941a686d30326101425d84b3097e2e9426884d9002e004429b88c106e2027c055800109121b1c54c832f0b5210140a9815100060ba41fe818105461bfc52180c308aa2a5423d89c111d228344cf822d04e516a631683cf15420a8c376878312d629b431f86f310e621d42d447838186156a316caa112d6290c5b7852f120224ac0db89ff0eca21c44b145a98f8a1e0c370422d95921bca0c9c405097e2e942688017002214dc4608371013e02a40558001175e122454c86c7065e0664550896b064211545d8822d141a1514379896303262eca116caa112d6290c316866d154225ac5218909121a243c485852f174e2a544bf85810d460b9c116896b03262584439816d0dc508b63248871110621ec4b182f90dc208b42d4462d92021d84495818d0c5a2e9a5d9c8710c912ec64ff8a050de605b406f852b15922eb2116ca6704592ebe00b80ab002a14b2369c017015600542968405097e2e9400b80110a6e23041b8809f01521b4c2448a9915420cbc4b5886312c218fc06f8173175b156c151839897572a64061828117252d362c68b4c975312ac0cc8638974f126446684bf134e25fc3844ba5815202ac5d245b1953e133c2d84aa794da2a9a5d2c88b153d2e8e5368ae297432b5c3964b9f846e08c45564b9d8136012a2eec0c3173916ee2ee85ba869f2a7c1a78ac506492e7614d855a8e731ce439d82e6973737b43268dee97331a343d6870f0d7d2e5e15187fd0ab52e5654c828117272a6409d8b1c95a30fc45684b918d4a1a1211ac235010e2afa393c50909e21c9a5c7c40100aa1d54077813091db353c1488d4c872323b41c88af3198d0e461c88cde95e733446698af3197d2e367668a951d9d1e0e0b58782971712fc24741f5836a07d41734af595ea07f25c4c4bf096e27025c3c3cb07ba0f44556416190c60582447caa30a2a223a466c42b119900ee0cd803a87172b4c1c545798af22a8a5abc8fb16ae23f25c2c05d17072c445c0c04701792dfe0d0827896fb0fdc213875896f71bc466d45f98bf209c2525ca4b0e452de613f891b04dd2dde417810f0ed92dd65228731056a22dc3d2485b837e216a461c8c30aa92dce35b8e4892270a0432b826e8b4b244c2d24b71811a07fa5b7c52f05d621144824b4f850203441374b4d900e0e62582c0dd13b5256645e898b12b12bf669182431a492aae1378ad904e9297625f85fc9143020452047f592e60ba23f7c7f50fde348c6928d1b15fa343240fc281039a09e238ecaa30e022d3438e481d9bda37bc35d88a115391a5634a881e8ce719cc40f44878ce62072209c413090d0fd61fa8cde91db0e44670481f94ba207a2eaca5d1d65130e2ea8e451cbd12c625888ed0986375a52fc4b11ba527a62588dd08bab175452f44c99cc61322148c2911531184654e8aa112d620bc43082850c2115be2b78aaa81a72b24069829f04e10d1654f89c1137a27a4424834488630054218443f887e110c5824acd969e2b325b6c281123609ca446c8a50b8a22325a2c8b11689040e4548102909b2a84282884c93df267442285a293931b144f7403b818200ea20dc41b13912dae39a85c5107d2106184884096d32a641eb8546871700341c54b39861a2ce254ac483152928ee51d8aa0915b22b454e4b678e661a24364868487c3023c1f044b98d0212e241cc83915312d9604d813296bf0a8c14d88f496b7290c38e412f826a2b640974b53945e1c125a8ca470e092d26216842f05c92d165368aa8967f194415e452d8a5a2cee2518490967310b44df45239cc21322127c52305ce093c4824b379156179c2a94431886226fa599c84f05c92cbe4548a4712012cb64d382ea8313015409a417f831205fc38646978d2e239a36fc44f08aa05b425386de964f07644c14abf839a10a2081ca2f020510a6140820282071cc455f40fb82062b5407d4427884e10a41724b2588020f2a070c0e10ead2c8e14d80dd080204ca06cc0d501b20b92590c69510392c7e1b18367155920ae41586b71541012e0998ac5026d011e023804b04052c7654c80870d512c667248b1794be39742ea4b1385fe2bfc35945d380ae174a588c06100ce080a02ec05d00c6080a4bfc71312fd1cf639f873d05cd20ae71f83b91c810d9e6f683671bdd0d8e6f78ded06c62a7a1b3c367153d131e41584c68c5f218c3174b0d8bc61f043d0c7a316821e82585c29b0265284e5068a130ef12c2605d82e8960b11c4581c1ff00be0812580cd0d0d72345c69644119532309c2084aff92d62a72322c2330c892be654c80c30a8d2bde387869b0e152bbe7908a551e3d15962f487470ac92bb645d88bf05cd2ba645f85e90b0d1ad66918d250d6a1f0c5574ae7834e0034184803d12e90cae01e832a95c7189456d498189422602357cd330d5e343468b4adf8db209ac0c582ea8c5725ac4588a0f0c560b9a56ec27515aa09b256dc8bd13161bca56bc405117a1bca4fdc8b113f5)) (q (ReplayFast.packedGroup 6 0x1344460809f0152000445a819d0eee05b4344868d089a196417385cb094e15ec46241b9921e06dc480419d9542171445a852512d626645dc8aa10b8a22d42e580990ece1c3c45a85c30d3a0b9c35f857b13aa1b8c2538454831b262c5e0416789a2002404784d91532031c14081ff02da10a454f8193153a2e9400b80110a6e23041b88aa1015202ac0008a4302ce000405580a9014a005c008853706e22a8446084d909a22e940c98a990012031c047828103fe05b44b98a9d1422067445a80c30efe028c3538a0f02e621d425f820b0931059e2a7816714c2030c2ee8aab0efe156c36382a31772063450e82e70f7a1f0c3dc857b045a1bb20b3c9990a9e290c1408a9d01861774555855b0d8e0a8c0dc8bb9031a28744ec862b0f7a1f0c1148166845b10e429e422b900e1a9c3d4422992561bb2105ca1114122a742538a9f12d6030c1a78bb91762156c38782a301461bb4431857b0dfe1b6456f805106be19ba0fbc57b15bd06e654e896b018617742ad82a3148e2c340c6862b05ce27ac43186e304d625fa0c6c18d0b31031e54f8009011e2a641b88aa1002e004429b8193153a25ac6e18ba5197e3b7c26c8ce709a613444608e2b014a02a4055800114da2b8c61d80c702860d0c3408391198e33cc5bd8cf11a0e06e465686f1184e0c7c6818d1d0d5e14d40fb88cd096e0d3c10580a9153e00040558017002214dc1b88e2b1182136426884d31dbe2e9465f8193153a370c54c8009037232b46138ce714da2b8c0638c3b06861a041c88cf3198e2dec6788d0702860c7c6818d1d0d5e1bc429a81f7119a129c3618aa112d62d0c04782290456149434487e5030a0f342e5422b850207fa105cac90c5613a42e2818d0e5a014414082030aee12dc11882370c8a032c1ad87830416150c4c0422982da153a0fbc8ed14da2b8c0638c3b06861a041c88ce719e61fa46638b7b19e2341c3f787f710161b0c3788143154225ac5a18dd9011e381457786b71c2a395475c8a431d4a08a45178cf90bf634bc6a386b113d2379440785d7102a2c840fb8ac90a5605b414081fe83ef23b45368dd9153e023c72a828103fe25cc0b6854f0c5616fc0c68577047208d43c58109082637ec6e68e0f1bc2388c6fb8e371c1a393470f85231c662b3c7248ec5162e209c0fb422991da0d0c340839119ce33cc3f48cc716f633c468387ef0fee202c3788aa112d62d0c5368dd9153e023c7028e151caa28944cf8ac90c562acc2e2818d19f215dc14085fb047208d44b98d2f0f16351c209845f14be37346f28de1101e27d42eb8e0f102a388c5908e371c9a148c5678ec5104e04246fb8e0d1c3e38cc7248b1703ef3ab44bc8ec10cfe13d4181893f0b8e1b6c33d8ed303e73b3476789d5171904266f68def021226120dcc4d1013e05ac32c400989a2027c004816b0cb100260c98a9d06e2005c008853715322a844b58ba509a21364460809f014a02a4055800103ee1b0c5a1858703262a742688371002e004429b809f0156000405480a5118213645d28a9903ee29b45508ba10156134404f8193153a0dc400b80110a6e000405480a5118213645d28a9903ee1b0c550896b0d0e07cc004840503722a8438887130e2a08b429841b98d7a1ff2004c16d089e1a241a5811d154225ac3438bab03e6113424e84a114da2b8c54f895f12c6037c11487110e261c544bf85310a5e27e45138a2b0eca240458681b910d217b4118863d0012260440d83fd161508a6227811d00ee2eac226849d0942129c3618a9f154208a4298852f05d627e43b28b0d10de08c437087c50e1a1c2c02c84bf0e5a0ff41154ba1959218ac57445878a562a844b58b430d8629b456486f313f618ac2c388f10ec21d945138a2b10de21b449586e296872b343a58ac88d7b1c343858059097e1cb2116ca27145614f2115c403155908a622684a7089e1b0c00185810dc208b43e280870e1a1c2c1748059097e032c19241f7954225ac5d086bd13fe28445038a6114ce147c5508761121e25fc114816d03ee1134227889b094e2eba114c51f15421d84487897f177612fc5a189e509321aac25386e5050208a41158a190f491af65d08aa117661af45e18a9f17422ecc35e8bb9176a059c550896b176e1a1c2954bb7976e05442988a2f13f214ac2ee8b0d06952ede44d8581176e14aa5e1c54f0c562ba25e0c9e305ce218c4b0416781862eec25f8b430932129c37186e502ce0a441738a1904e62efe1518564976b2a844b5870f113614c45da8a27145624aa5ddcbbb05222ef63738b2996521b925ddc0c304e60a8c353870a9773030c38985810ad21b8c14884a704e613f415181808d7b2a844b5816d089a113c2538bb9154225ac0ab81510a6228bc4fc82810d792ee60fb8bab113625fc5d7c58111922eba0fbc0c303ee08442ee855b0546291c3d24bb782da1a242268baf089d2ed6550815702a2243c29889f91202178a5d9caa112d628143b0851f121e25fc5d8c0c30146283c0b9855b054614a25d0c6c70d8a22d456e80a305460a6c2f485988d7b0bcc54f8aab040a1af42448b0d069e0a6c065827305d2037c0288ba0975f2eac253889b12fe000c370829115562c0c35e848905d22eb6065834e975705540ac889a845b11340ff84a704592e9e3f187eb155d064e0c98a9892571c4438a853c91d3) (ReplayFast.packedGroup 6 0x345a03ec07d0ead2d4e2808aac81eb03d45564b2d89e605ac2578427089919f633e85be844b089459648418902120c17441e983d207b4226405380a603044204031807a00c2063c28f07e2031a5a1caed0f311bf606182810df92d06293804a82c316240b04a8b8d462d9a51bc4f3151528d651b8a35155d2c2e19f82bc8813179c5b543a7874e10243cb8b098d76370a57dc89b1662172a577c3dd0a75143628684eb09c12bb63c9879695c720bc5474ad585120fc429d45e182a214bc2f085f2812309b4048826e95672d043834a71908a29c2421c8030e451d660b28758905b210c4164a838d421a1253ec3cf05d6162c0fc4a7193a626ea305c8450c1528864878a2094df03742c94397871a0e5c4a24a1b93a61da250bc5e716ad26464c88722941f348c4138d2493f3262c4b249a585e60baa28fc51f12520baa026c50d134900ce019804c93eb272c4e88aae93d71ebc3d6889a8fef274c17547bb852a2ab2273c7bb0b8d0c7e55184e70a1a1382141c2830fee0c7a42ec7f70506285a3cbc85d0f2d0e6e14187f70735204e42e88128baf21742eb43a785061fdc1d3478985061fdc3c445fb85061fdc2fd49dd850629c233ec2830fee19f2434c2830fee29ba242c2830fee12121a1c2830685184e3fb86128a6b1fdc14185348fdb1fdc3f6400b8fee002c67a8d0a860721a418145c790d2171a4e6c85d1c1927263fb8cf292f31fdc678475590ba383a271c45508b2138a026c04d0ea9251655184e315f6137249fc33d0bdd22de3d688b6852f05ac279844c828b0a5c0a28b6488131fdc42e82831bb2102249dc2391a19249e6978cf90d2523f611f8aac91db1bdc2da478b8f16104a46cc1650339231606d807705d10196032802f161121d655188b116a521a678f8a511e41217670188c11c091abe68e86ae8b93172454f4827848e090c17447f799ce073c674452d884a14b2228c45515ca11423f4c6450da91e461f78a9c8bbb3b0472485dc8f1b021c36a4763959e3b12195c3e906551d161f485a28e6b0b3c190419b83362172399c7930dff1e342df461784ca211455b8905130e185a196ca9d05d200fc19646b3859e13c422a45d9859e0cca2d1c03f066914e63778a410921013e027864489fb09841548ab688bb0a6c0cc8287018609e2103c16b040d0aae20f84f304a1099613282ab156d081e146820688970a0c61d814308b9104647f8b5d11f9101e1738aed0ed905760b2815c87e70c544458a9e87cf1044141cc0f01be304212dc25b05062ada1f0c9e91bc90f66278841f0b9a2bec27143cd903617ba134c4a709f909462528926847b1f6469c42018e661cd4173406380c6211455b416f899e08f41a9407182d20802031c6a7134e279c4f289cd13a62a7c25f83cd117a073c39882a904d20a0c1558a9f000a018c06f807104d205540ad89450af901c638e84f300e20c5417f876d153a028c2bd875b15320fac14086ff15060402038c2690f8a1fdc54e85a30145018e3a081cf0e621d0c3a3826905060aac54f8159000a056c03181cf0e620a0c1558005142213cc038816f07d62a6457c82810dfe2a0a0b7c41f14220aa413482830d661f140b7849880e32a843038b1312d61f1454e40638e3a298441385fd034e066436381a1034a1d1425184990dde108403186c7039e1cc413482830556168c05188631392216402c80d500e209a40aa815b125e15f2038c6070a0a021416780710896180c01c8169080a0942038c7570bda291c47f406380c61414167844b02d21b1c53081cf0e62182c47f86030bda1e44202892b01aa1c3402c825080c72a8430387630a720fac54c808f07c21c4414087e90cae17641ec802b0d520fcc203806313ba0ba4371807107cd1fa614086570daa22841374745855209a4141815502b62a742d180a310c615ec3ad892f0af915fe20f8898879b2a8c1348283055612fc1e68aa3097e15fc17f87c4879b1d142518a9d1532073c3f48aa3083e1cf41e6876d09e6230443447e990ea21e42e6837106e6290422f47459546107c279845302ca1fa44608aed0e8a13723f4caa3083e231418986f703a6223c3018aa10c0e24bc3f448c5883e126243ccaa112d6181a43acaa3083e230427988688fd324c4589457f8fd20bb4551841f05520a0c54e88630af61d6c4b58aa10afe073c0b2888e90d3073c26e485b90c627223f4c4a709461fa454e4251825a04bc1a4825100ba133c54f482784d20a0c18a82ff0eda028c54e82a904d20a0c0aa815b0af61d6c497857c8fef107c3e28499153a129c3f4c57b081505be54e84a70b461d742de816f01451f16251841f09311e0e0cc84938956124a3b3c1a110b51bfe047808d0ec51b6640388788d6309fc0e6837e8cc7016409a456b85d20b342b5463d882634b46a04631854628722eecb171d59058e0b1844c80c30e8403083a8882723b420945bf91da198a2c3c8ed0d61158647687f6873b23b41ce43a791da0e9a204c8ed081113be278841908a9134e0688a9888bf07341408aaa879b218c318435f954628bc4548728846b2a8c458856084632a8c53688bd0e3d08a669886af0d7224ea105c2710bf229f20cec50503fd064e52785e916ad059e50d8ad511b1031e277853a801300241b88aa102ce171405584d309b214940638a9f1532064c54e896b174a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d605785c880df01d403781b0821b11f408e810d08f6149c5a882e8972315145c8407d97762b4c03e4c4582d2090c0fe43ff87fe14443754c43869202be057872c88d70b5c2354c418ace22da61fc8490e592e0e0438b828fe7021c3f9449f8bae2052233c4671d710d5624f8355065d1efe3df82ea81cb101420080e4987b27945d34c3987b614dc5fc416f86a20d5c0b743618c8a0d845cf4a8780760b9211fcd231a4a19d4507823f06c22a1a61bc8a516f91d3e3f5874e850b100c5cf416f848205ba087c10f050912a6452898b095115d62ba8a9c986b14442018542986725fc3704aff862a0bfc57f863e98631c4c3714c25945e172a373cba70dcd18ce48686329443293c5104b67894e1262305c52f0c160baa55cc73d15711a963528b668cbf0d4c32f833294c730945318315061e0bfc54e8aa314da22c44fd86290c4e1d042cd423595461cdc5368234844f191411382e8985f1124223863a8383290c335415d838205725a8c087017925ee551874116a1087e10f82170c751d3e4bd874e8c67242429785810c652e9658b8ba51c91298e25e81a10bf91d3e5318a2b0e9d15ce54e88630ae530b65568b9f0516080a5c2c07303f903ce079897296fb262c31286f28477129c24c41a38b9614bc11d419f8346067a43bc87715391a16342816d08a50906122824105d11c9639286aa96b3050420a467f9dbe19fa319c6330dc1241e0e980789167021c08247978bd614bc4228a4f120d179e5be8796844f021c5c242098412089c3cf44938bce23ea087ca9d16b222cc087862f0ae506460c88492864b212419244a992d618bc4b040c78952031a615c4b90de22f12614c545151d309654c8c1f8186307a610c1690c7601dc2294b9d82762e72473c23318411a6634c88e6815b02b405a834e9847149c3544a33897a28cc0cf848e97bf2f7c766419f833e0b92610c1690c75307e0d0829f103d307620f84988e031c145b1870096cb04ec5b24c1b9a5a161a474c7bd11d2209a5c7cd230cea283c47e81f51036032c5c74bf193d22fc260ccb0305d1305e58882e896ff246c5bf4c15954629b443a444b9532309c2254bcb850e2f2c06881cf0415304e6fd8754982316fc3c486b90dfd303e2bf8a9e8beb1a9c0c0879d0bea1e92606ca450d4e166450e81810beb071c2fa4c0b82120bcc5cd446d87a211b2526c4f3039a13724d3c5eb12011c6e151871a8e47262452688090e4517d64e089a70bea0baa604c31708421242489c91b1225301e13f891b155530163cb87930dfe2bbe23f8003141d103e2808aee86070c0c20740d3933a267c0694c038a8a2a9a600c82b098d2ffe4cf899d15911d6e3fe872b0e3505f60be875a97fb1e2c35c428583de0a143034bfb9c9213225fcc0c516492fde52f8de497a301642944b3597a22e6a525c1dd0ef91c6e34d87ad0e35088e11182ea91c31b3c470498f94d6263c5254ad9966a1e9a38cc69b0f491ac635381810e161c64175427583321ac456c8274896b1a9c4d3443b887612d25fac69d13751c6e3d38b35113d1c6638c871b155d2c6e58d84dc97e70d0c2314bf19bca2fbe6fd89c8853338ac3cc418f831e0a625e4c4f7011a080a49fc33b127d01b6028806c8d0733e4680868317912f6671c8e4c971f0f4420a4b7d9bb21e4a598c2f1159116fe67c85fb0dfe24ec2df487992d621e411dcb310ec905be0b7823b06a523f66918d250cea23f2383c58b0e0d0c463558602819f033c1888b8e96ef005c0098b7c8717004c00a838a95cf21840a78b76902707345a745618022003c57344b18ac212c21cec39d0961202e2b0880a88cb0e7440543038606119221dc30308751d563aa881295c31d5471249c98eaa388a1fac3f513910e461c889c88b0f351c2c3497999ba25e236fcae10dbd2eae5ec8aa28a1b1434551432b86562a7222ec1d908b90f661ec8aa295af056c5d548c5953e101402b83488f0b18943c24431802210c2360c40115ad179645985e48063030401846978d821a5a0fac067118905ee0bd81f497db11ec23e852697d702cc293473f8e7e17a43fe8596956b04f455a4be983a602040ff4be781021df24fac9f51d9d2ae62f58ab897cb13cc26e4be39c9a38ac71b4be185aa0af20bac08502e9228e2f488a290d3035c03ec09700f916fe43485be976f2edc7664bdf93963b3a47aca4f0ffa23d2421ca4910852f76696878a97b738ac71944138d5617b42a9439b8736104a5ecc4f10a2a25124c8ca9f099e0ba416a834c84eb09fc0e68274926b13cc49a480d901a26425ebc6130d0517860ab85e097ab293c2f5880711eb1a9c47a49cd9bf227325e9c6b91a592b8622a8ae1089d2f4617a81088cdf3b3476785f7090612043374bcf8baa3b125e6cdc5153a2a7c6ec86bb15d92a564ea8a94881b195c2064bcb81a210325e4c927047234b25e3cd450b0d2f1666d89788e431c8423f45e58b8a17925e1cdf71399198e2f686629783118c3094bbb83a2074c1724bb992d61de22f2c72f0bc929660618a58976f21047674bb58c26340a5d9c6130d251b6e6f68def103a227455745c78db6171a399c7330f2d2ec66e78de0975f2c5c6e68e491bc22e967198ba19bee273470f422583020892580ca0f000a11fa493cd031a1a2c0468b892696f738cc58c4b6b9a82104a5aec6131a06) (ReplayFast.packedGroup 6 0xa0a316c62d1c7d203e550837310a108764078dd91bc9086e1858976825b086c10e812c996712f4632446387ce118a658ccc7178932be18282bc90cb12fc5a5441d8a0a239a0afc41d02bd02d63fe886480cb019429380b5073d2c9e3878528835305b40d48438883310645934a25948622a4512446d87ba11b264acc95153932ae55088a50c0d1e9e40385eb0f4d32a668d8d3097331a6c5cc4ca787d22a841f588b112bd064625e82ff03211e0e17f8782994b279446f495994da25625f0c5eb1316159a4bec98b12f922fe17588b70bc61ea23ffc7ff0bd607ea249c8bf092526363ff898c857f0afc5f043b19c7e0ec4720405f95422c44045805f01792956550808d09ee2952651ca9f1bb204244084c7795461d2c50c462d98ee39020b8c1690c59057e0af81709943128c25e849a89f32a8427c83b7073d152e2a2854a993f030c54c42c185822f82392ca51148e13822aec55d0e492d2e363848e950722d45414a7394e62a74251803d01122d2a5a3c2ff153d1b765a386dc9413059400b8bbb09e62c0a0e3c7a5038e1e723d3c7a714121e7a64ec16d02d6160a64dc91b169d30762518c1c964b14741e98b2498f3142428284f3154222c438046cb825618bc3654c678e261624384466782aa05444bf86e11532160433343ff8b161c4c294429d853a12ec1ff4bf593aa2fd2632c6f7091d2fb60e2863a8aab17ac52785548a772fb440d4289851214ea62fc6f9000622e2138c2a30ffa09c262dc5451431312e52785f48eaf023463c409795460fdc2e6407f80fe025c3ab4c3f95460fdc26f4331859a0cc41cf4b6985362d02269c4d316d12c9606e8b2496971bbc54844d7839e135a2a5ca4316b62d2c38f42778502246c13b4041810601041f4854a98732c5c14cc2991c9530ce212889889af135c38f4be5861e25da58dc1cf0e6e0772365c6cb10b1137e5518b1b09bd2926452898914922402578c2d3052d10be217848e8c1f2a843038bfd0c1d25de1b68c568a6708dc23d853283bb0a344bb41db83b6077437b4a5397ca2a8a0f8c1f103ce1e7a3c0c4f3039a1e0232dc4f30cb62a8a1fac3f519a20e441c98cad15e2334a0ddc71703751466529851886fb2a8c45e837c8cbf0bfc32f410f821e2a82436cc65153d1b26436883110de30ca342c6c90d092dfe0688b7e985318bc62f45fb8bf60e6a32cc1470cb12e4617e8c388347068c5504485890a316a5bbc14717212bfe0a68c2893f729b44fd41d383a6312a571c7e518cd0d5617f8354931f0c3c57f48a39156228a402c805131d210e4f3884294b7229c57145cf801e2dda219c43303b6296a26dcaa30b9e136a2edc5db1545292e1b98a4a8d071b343414ad995b21e9232ac2a30ca91d3e4ec874e82bb108c0ae4be7880a30fa474c7c111d1070e0e18be680770c4c01d440991561022573c14915cd22e645c8e3e96b72d6c55146158292053c5518a430c2921e643c8aa095d7123c57584989933167453c4c97839e142450284dc992b128c1ba4c9389461262648c9e505f13126251853894ab31245504a09839e295450484da95132a24551497d949e25f2264cb730991323e17a86f8991b0b2c3304a75977629d2645ca41091d1c063808aa29913290c48242a98a0a0b1c15448b99c8220ac45c4c8792fe1b8a642caa1059e2132641cb110cb9312616183a0907304ec41c426d882e0c3c62441d5853607541364b7f85022dfa640c2c7089d190e06f8642967f2cfc1724a4b8106292a2ecca9d0946176263fc4a7092131f63638490978332fc65686f1178131ee37b860896e30a0427b81cd16e131e60e684f712e531de48a891d155d31d60a4812b028e0632639c4bf0f8931c642d85c305cd15265518731148a1522637ca9f096e0b643964bd38d6e385a341c74b0a5503fe54c803f027a03fa07ccbd30d0503d607c80f498db023454c4c6b94c62a7a560cac1026d31a67258b1698cf0a443f381fe98cb0d3c1a4805100aa0ba416a82e48aab262c2aa4a87899e15ba53fc35b173d017e02f8c64937b22f453f48978dee2a1a0b1c4a502c5225625f84b70d4626e232cc6a311c10aa60b5865884c3098415489bc872b225c44a839495972a8456583a298cb2a840338acb18c1318e6808d1d04513186033805f0745317e17389e310b1317616783aa98b70f9c3408cc7178a340c29a8bd307353166361809898af0f5c5fc46d18da2123a472c7ff11c92ff60db81e7147517ee2fd8bfc924f161c37e892693eb27d47664c55884a107c3944c53810227e2628cc3b02862772627c41708e209421a3ca9f068e2c3c1a64b298b4e1b0c3738ba716511b9e36185a70dcd313618a88cd153d312e0068515010a1d5a4d3c98b134d19562f68655025929d6551874114e92a263a0871e94332a8c521823092772a2454e45df948a177c3d4478b850206fc50c4613984e2a6461d81430b7d0e6e1f38681198e2f1423186130d0633e42fd839b12761e2a624c4a513e119a600d801d003e19a2623ca410df9232e0fd88ca912f237c44b839496a305a4239844e952b02040824a8d91ce089a207c4a1051e103a4fcc16b1519261647e835b047d070655185450381172654a845080eb04c403a85268b530da44c2447d92d618bc3bc41b1914a27e208ec52705d2025c02540af8b52113203ec07d05c9)) (q (ReplayFast.packedGroup 6 0x235410d81630c7e07344378ae30dc1058e16983eb11020cac37040cb948622f44f086270c521514169841f153e04341788017159218bc4238ae711d62a8427881630d8625fc0e88a3702ca129c57186e111022f9431f40698c4e18a42a282d3083e2a7c0868a4301be101449889410642032c478827b0432338437b8b0f061a2a8427881630aee2ad40ed80690d8623c42bb84f111de107c24b84a702ca113c2198ae3156e15d442089d51349086606588ef153e189c31485451486086425f84b713721a9a10cc0cb11de086420f810d19150ab60e288e68433189c3148545117a29b4169841f153e290c000800916722b242ce8ab70cb229e40a2821902da23442278aa11576120c30c41ad953e1cb402a84d08197101431386290a8a22f453682d3083e2a7c0868a4301be032c20283550c4e18a42a282d3083e2a7c0868a430002211c4f78ae7154213c415686f700d2043454f841f09e222f452188ff0c722a7c0b183130dee17b431386290a8a22f453684a1094e127436181ad0f961f4424d897f1445126e29486e500b205b40978ac3089e0a8429d42ad94821352065cac90b3a0bc453c81450dee0ab442488f70cb21a8c2bb816d156a113c2e18bed0c8a1204065864e855b2a7c17886f7117a107c47f8895091e17b454f82f10dee0b4c20f8a4100122ce42b18a9f112a29b40a2840514c6289c51586590d461b3455b816d13720ab4495844f0a7a120c3fc8bd10935158e55086590d461b340b6856316e1193e5c4864e80d3122c034844c835b17b402b8ac3035a29d43ac416382c6225a26ac605153e18244dc86a6893704d45f5872c8643261c4c483550c4e18a42a2841f153e0434251888505fe220c1908001108e2b9c55084f10d661cd40b68c1d1676270c0cd89d113962e9c2c143218c4e18a42a28a6d05a6290c564859d028a0c840b6868286ab189c3148545117a29b4169841f153e043452180df153a128c17f832f06ae0d4426a84050e8205141aa83210da605b429387270002211c47f85ed026a015419e82e500d2126a393c6831591135654f8a9d05a60bfc251832f06ae1b0c45e86290c4e29b40868a4309aa0d543a044d5948622f454e86270c52151453682d31912211c564859d028a0c840b68b7686ab2a74251854505a6107c53c814511a22a841f4835489a30b940048b3e86ab2a8454e86d30d6629cc4d6839e86572a8427882910fca1f9c41c8331074200ac26c87f4854f04c42028ac0828b14243938a25154103ce29380eb01e5047654e82cf065504366748aa10c4a22a45368a4305de18a42a28aa9105a00540068bbb01021df42688ceb01be233c2028a9f139a0bbc2a28ab5002a00345dd80810efa134447384d5013a164452d82d3153a128c0a280c705fe0d5422a83e5065e04341a88c2d054e04720a2ca9d156a128c06382ff08aa1984197810d16ca05141538352939b2b24341816d05022fa2467c015001a33a455088a914da290c17786290a8a2aa45dd8081105a1df426888e719d60de426a863f12e225ac4678a9f153a18a42a2874b139a128c3518683065a05b434248cf9592211c2c888cf191133ae54f86a7148633a4314882d05de33ac00a800d154222a453682ef0a8a2aa45dd80810efa1344341816d05022fa2675c62f04ae153454e4257862a2b243178257153a2a9e25f8c1c91c3055c0a886ec905b33a455088a914da290c17786290a8a2aa43a08aa70a1233b44168ce91542298c54f482d8ffa15dc36186a719d6178c0b688e114b620b454e897f0e162a7c25f82ff183933b654f894119d22a8452186290aee178c531831505de15144548aa70a1229b45548a2b144e1d043fe86c310861a9c675816d11c21a0c430824f153a24244858c1d097e1ac2675c28117d133a6525800d0026145406f89070bda15da673c015001a2eec6294ce585a62cfa671c0770c7507ae0db81eb0f452dce3da8b7299c30c5417f86f7153a0bc452d82e699bf11dc22a46858d0a337605c844c950b0714499477782da023c3bb8a8499b7298c55043b987720e7a57fc02300360a043228087037e1b5242fc0c305362e7242ac8550932217c25f8180914f030c55a460d914e18322c8c14f0b222bfa66cc98b0c7d335e4bf86c30fca026417585810ad23356370816d094e1132669c5eb131623ea668c7bd132e1a6c02c879f0bda17ac09a4ccf894e128c3ae42999c2e1ed414c4acd8fae2b324edc0c313b50676046819c8dd71bac5b848c7918e2a8a666c4f7085613924e6c0df17291e4e4e68dd90f25150e1ed8bf88983100c2608542946700045194ccb8d4e1bb4355817f03161d7a664c6ab1911295652a8aa0990b2a841f48c84998b069c3044691900e1a843484b2d85ce0004520461b802a0b1459646198c36000c4d640859542021430c46e382da113a36ec6dd0dc532861c8868107cd305617f81a119412d8e3778892846b2a8c11a8b631829330e2a28aa29983291c3354cbd85221f9413940d581aa05d265dca511486136a375c6a10ac5145e14d84b70806145c3754cb99bb22a7c10e8811161227a252ac3e914a920fe1ae8a7e8ae315c42cd4079923601e23a6c74d107d21c609d8870996f32fc3788cb0996b318c5e3422f8452346c37e8d0c830f08bc0c34c8f908e101a428cc8f11710a0e61d8a990286) (ReplayFast.packedGroup 6 0x3e607c8cbf07ea0664094878518760d0c3408cb7035a341c11784b1124e0a0a094c4ab0332058c21280c303b6266c65b8681068630ec094856116f20c1424840f9997e0fd43788143195a0e4c65b81ad03b61e1461d83431782074c68184b10b0e03e4613853483b7328469c81ad1a0e0e745e3878b0429067e5e3839c82eb32d41ce416382c61b0c39b817514da1cdc5178a2482eb2a846428a19039a0dcc0048a6d0fca1cdc14080c31482076c325416387ce058c52c8d0d1a721a041c88175073a2f1c0cf8c2b196e240c65641639a721e2c0cc81a11a1a32b4650839302c632dc1ce819f178d086e1a1868084332a8428e8c8483a7341c68186ae832332b41c9418f831e0e4c1c8800b0432063c1c9839103a6064460f8cb7035a341c40586af1a062f041f3421999f234143f7880b18c630ac1f342159a1a1ae4654420f8276022408342058bd6293c1154191832207bc55141db8c52189c0ed85450d4907be53681e78fca1cac05a85c303b729dc5368741148a2b24027899d0e3d074e0c8872b03a62a8c53687fd046a2a84321886683a706440c783930722074c1a18c3b0e56117436c41d3985606b4405819f08ba34320e8c2cb065d06460c78393072234e4232878b02c5063e1f386810722002c0c781d1153e064465641d1996e341c3f7880b033e318c3578d0d19f2340c0e887850505074664f8aa3195a066440f82210af106de1c881ad8016341c3f7419f9a0e346c114418f87ce1a041c8800b195a34e423281630fde341c65b81bf050e063a0bac0c302c60a6c2ab41639a1a002c3f887ef0d7233e468241458a1213cc2ed411d8bc2182a086c4eb0492081207bc36f02e903b654c86a90f220402059cb15023a1bba034c01303a5013e54c8625021a2a7c02780ed148601a43138629117a15140598aa101ee0b9c2ce865902da170c5b840f7908e2a3c4a088ea8167290c54f804f021a03b403480df028a189c314854505e6243c5a284f3038a239c0d680df148604340278a9f01da051403486270c5215145a284f3083e0bcc0e288e7033e058c361890f117a03dc16680b3128223ac12785531092211c3a586590d4617b40b68685089e08645d641ad917a0ba455a84050aa617b45b440b38a8a107c54f8a8f0c7e0b9c2ce840505e21964351816d089e12040598b890359067e1f5896b153a0cb42518c8c82c7037c521810d009e2a7c076814500d2189c3148545168a13cc0e288e7121e107c53188bd05e607bc3b28a051456289c0db81b911fe29242028987128221244238ab50b4e1b0c17382e90cb21a8c0b686bd0d0a1fe4667853d0b520abc32740f7929224f44bb8aa1121e032e0dc876480d301a40a2804f153e037c3138629117a300c28485450a261d04466854d0942127454e89bd029e19642e1816d17da08dc10a820f0096130440d4069809e01a4313810d153e18a42a28741083e298c07b8aa1029e19642e1816d16e101a603484bf183a2a7420f86a70e82013c52186270c5222f406581d1137a300c2a2884513de098413286590a12286c3714069809e290c31386290a8a12d40344145809e107c54f810d14861cfc2bb86a70ffa178c314854501da051436181db021a2a7c027873f0aee178c0a2841f01da12dc24c854d0b6a129c0b180cb03ce21144d58c8b153e0b1c16c8aa1033e0d3a0f3c7410c52151454e89bd029e1964361810d153e03b43fe86a71486032c38588450dae102c4e241db83a2089425e8163091d07460868a9f01da18a42a288bd0d4e107c52184bf14ba12640b180cb108a09841328c8912622504667419f92160d643b4416394c6067c1638aa0828b043454f804f01da290c45e86290e7e300c28485450aee17b42f186a7083e037c0348845028a211400286a70e82107c54f814f0cb205b422789d3138a2adc52e8b510a4e098c0254145937a101c54e825709460f7a034c6c3021a2a7c07686290a8a1ff43538741083e01a455080cb01ee053c32c816d0dd503de3148ac9191e0c545198ac881db18a418a86f70b222cc2065c6a70d8625fc3fe870b097e043454f87410c5201a45508545183a2a744de814f0cb205b4375406992fe1b0c2a2841f19c2298c38584bf04d2307454e89bd12d61a64175858103161d4a027ca43117a01a41aa86270c52151453682d3083e2a7c08680df01961bdc13d80cb148622f44f086270c52151454f810d01be03b40278001108e2184573889711d62a844bf821b0d8618fc43f8162809f2a7c08686f70c4e18a42a288bd14da0b4c20f8a4301be2b242ce88950cb21a8c53c814511e605b45c488d10aee113c226848113aa120c55084890c322aec2e18515009e2fb2076c0cb0c4e18a42a28a6d021a290c06f8285029e1d2c32c814502da107c54f86f70da229b442188bd13c20b4c227844d01ee128425284a703b62a840e8897f0e2a1c44475891f03ce169455d857706362fb407680550a290a1620f810d153e032c37b86d1148622f44f086270c52151406f8ac90c5e00044238ae7112e23ac550897f043608ec0b1863e84f732242a98849108e17b4564859d0d9e19640a2816d089e113407b84a1043206b463284030a76098c0254219894203dc25f84bd096e12ec244853b00960a8c37e85f481db212454f83250e5a03b414241db85a2234464c41d1917a))) (q (q (ReplayFast.packedGroup 6 0x16ee57785ba94bb33e4582853294b332b437883a68b7f32b437885be93df22d45df89ee91a303642c9476d91a21db2524c1cf039a33021e9c51d07a60f2a51bc18304822c7a4a2c41f128928ce2ce81c0944b0b9c39e86a115b10ede45e8a47134d09160458245076e02f250dc4a30f0911ae238846b05d113fe0c184fe91f70c9447d4a19883e3052504c8a916b50d463a087fd18190cce54e84a305fe0b2c1a8833293ef0164386405d80ba0ba2298c0591885052e0a587430b3513f652086f70bf9099629882e684b7099412d84fc8afb3b347678bdf13aa27444d1853d0af927be36186c70b7126ee66a8bbc8b7b0c3c1bc8377191516de2db85bd137514c6423853093d32d342a282248dc3169c3708aae89fb211427e8a1a8b5f16bc55146918e861a424f0cbef098222cc0c18a0f0c79273613885648a6732fc29949cb9272221230dcc1b0c36123a299ccad0de214ca217c1a5085d038e0d380e30b71272634b82e6938b29845338aae93870dc41b98a4092073abc48149b98aca0b9a1bfc27f06fd0216550836f010926b61aa8cb6934b2a8c52389a486bf2a8c523835e934b22a4382474586ae1d124cdc4e70875235652388d492f313b41444797931622943cb48bb93ee2c74540430181860c020d9c1b306b1155645d855484570b6c11543f987f22e1a26fc4f10a2a137a4acc7d5087524f61d683b31559130e3cc84c2926322ac2fb455d8aba275c355492789e2317235fc4f11521031606286be8e93249c0f746df8dbe1d22493cc1f154506ce0d98cb08d1b38cc4558ba08abb18cc346855d1779247e273843a91e7209447f84751d7120d675688f2898739242614823906a3b522eac5d51045240e2ea8ec691ff2b3c41148f3959e3b1a477ce391c9d206671b88188fe338dc7274407880e1fc2005c00b0fe11fb63f687f08fdf101c3f7489d80161fba44ac7ed0fdd20a678588288f8f3c2c3e344e79e16139a41fcf0d10511fde78687c68fab3c3427347b794da2a8a0dcc15703711cb63ea8aa280bf011c02e805e80c30184550464d912a2a82265c41f0e590d862658aa085c320fc1b042b985c20ae444e87b70c3a19320a7c14b029e2a0a130c62904c1095e0a582568e6f1fdc54f439d86b20e7215aca4f056916964c385a4895f175c40b4223895e1cda0c2cbbd030a088a440c72b110123ae31280df1739228e4b588a291ab17a447d44ff915621421f6c4a109fe0fb414445df916e177a366c6cd0dfd233e69287bd1a4522ce0128023021122ae0a881530da119560ac815b0da1060e00d801d021105f60c1817c856b0ad432a811a9147229466c48958b8a22ac51d48879546290c1af4885838e0baa441c7931c3d172e66385ca856b293c15a488191be2b62370c9d70dc121fe35c8c1a90df385c5f7485d8a8a1a62420cbc309711bae55088a90dd520e6186841a905b2cd45764061859e13c4030479195420fa404187908fef2fdc26047f59092150a365cdcd0d951f9e5da8bd68d97126c36547d58a8a1bd233dc6bb17e1171e2e38edf0cf50ea655082cf09e20ea23c8caa1059e13c41d0478588e2193a3bec82f13791da62798a8c89832fbc4f984c08eb3169c3aac9e50e1508e611c863c85330a6458b47538a1e142c556474b9bb22d0a39bc2cf06691cd654c813b11651cb62128a188e4f17bc54981348c170ffc30544cb811a132a0cac013001e06545b146eb984a2a821e1c31507d60f0c4ad46e9842a33e463144939b9a124a2c8c0590b211b764bf82eb0b021b7236fc2d30dbd17ee2fd8aa08dcb1f9462c46d783c22902345cdcf0d151b4e15182728b43292c5204297894a0a5a298ca450b410a665b98298837305440dc853080ef01dc5c246d197362a7435d8a9e8213042454f46cf8de22fcc5d94071846601c2366c6f117651b2e2608dd91bc11afe2008ab48d4b18944ac41d1953a0d440e84693897e1262342c8010d8629f2148c2910fca09ba340c417096e0bfc649465f95320a0454a465989f62d4a327c41708a1192e4dd8bf50fed0d661ac8bc512f22bcc231464392ba29f230dc23909d517ee1eb884c8b972f140d983428b771bfc5a145a592d225922c8c0570e05161e02c85848ac7327c13c436186c20d943224557978e32e21b0ca7f06c1152e374897e8a8714bc20845358a260714666453388c62eca292c7bd0d7d13ae6868bb289af114c583844e89ab1acc05787d486870d0c5e2897915e62fca268c21b196d04a63f68128833f101c20587ef042a067a260cdfd139112e66fe8ae0896b37f43aa421d94be087224dca5f1bcd125e4f4821c892727a46f3448f9a5e161a244cd2f16d5121668d8d3287eb0fd4682443387ea341a005c3f500150e461c88d0488170e4468344078722002a1f3c85d0d250e7642e8d0286b30f9c25c435587ce1a021a1c34309710cc625384bf09310cae32f8a9c85fb0bf459243218a962a8a178cc5b15450b461988aa0855f12142fd42858d861fe43f187e085070bf42a1427b87b6329a134c4fb0a6509860a386ca84af1d0c5bb40f7915616ea06bc0d701ed03ee07d8a98846f05242c842358022186a115c98b092508a621284d68443003c50441d38e5e228a0d6c581110e22140d141759876050c29a41638a4a172a094c7ef02e903e60b180f9084a068435684bd153d) (ReplayFast.packedGroup 6 0x206c12940899d721a9c5ea8c3b177221fc24b84150eb61ff43618a650e5629ac47a81c70cee17b436887b30f561ec41ca8461093e11a446e82bb17be07cc2fb89f50a7a022409d817f12d21d7c48a80bc88d30e4c658840b0dd221fc70b8dc317de37641f044419d9a3b3c4e9844119ad118637c862d13ca060220acaa3083e2a841c3c45f039a069c0d2888e84a71cac36187fd193e2a745ea84610b2e19dc2f6839500961b7c129804510750a4655080fb0d4e2f5404840fb9546069c0d285151072025a048c0c3154615fc20f84f107da16d431c8313061a129c24e8c3f07ee145456e809109b60a441508b5f0ea6142c234881b0bda0ff41f185cf026a05b419b8583082a01141c380fa8d632a7c3df8a0714da299c5308dc30e9232fc35c8d0d001634e4232857f195a0e4c3788cb108161ba45e384970e62385c7528a9d1caa38ac3d78bd51876050c5dc863d0d96175c59086db0d623ae46ec896f17422a542918763104a208c41581f3184e2a4c608868f15da10ec5398aa890473a946e18749197e1ae4686800b08ca32b41c986f11962102c3748bc7092e385c5dc863d0d96175c590882512de2e8471981431632254433f84f50876171c41184c70f322bb46088c268d631d2454e857f0e621ebc36d8ea51caa370c65f86b91a1a002c69c8465195a0e4c3788cb108161ba45e384971c56385c5ea8c3b177218f436585d71642030c0a1847508be1b1c5dd88ef0a4623fc6ec89cf15da29cc3cc883515261a3c21d85c71da620dc2638e3f1c82247448a89190ab60a8c50e8ca50d61273e3a48cbf195a050c3788d391a1a304461346db8caa1b4436d89cf17311efe54f8a470e921cc43d78dc30d7229b469c86a717aa30ec06187bf0e921ae46868a6d1a722f5461d8a7f195a2ee431e8ea51caa370c3a48cbf0d7234340058d3908ca2f5461d84eb09a21ba45e384971c56385c36585d71642050c52387310f5e2a745da8ae311de38cc291891f163229cc4158b351bb22bb23dfc7bf050e066444c820b0eea2cca3dfcdd91d7232fc686800b08ca13ac26886e9178e125c7158e171d4a39545dc863d0d961efc2eb81f3105639545908eb91c562374291891f17562c642fb8e3311562e846ec896e97771ae46868bd518762ee431e86f1195a370c65f8ae31822309a5dcc4d1197e32b43788bf316b92ed63a48cbf0de234e46868c11184d2eb62918bab96421f1a5cece3316a11d263a489da96a31fc45a84b9b8d6e2f62599c4250a91188e4588bb886432a8c56d86230641188643089e286432a8c45e8adb0c420c8253bcb33106a3ae423a899a8ae32a8c42d86010ae11efe1f0873712de175c53b8b21030622ac3df87c68f1f2fbc6ec83e08ac7291c3c78c4084ff09fc0cc8562969b128c3498b4c96a32fec5a84a7785c62c845d08a770f8d2e2624f86cb16292e1617182ba96ef3ae415d4b73883e2cea5b5c5d512b12da613f819915552d6e212849896a729042fc4b51890e1f1e3b188ff0f8d2d1620b8eb88d9b2bac3664b4395d61bfa59cc5d71c6623745908b1917f6247e41a891e933717543e3ca930f8e266a48fcb39123e11d475c48df91be1fec50e4b33979e20944148b330605247e2ea891e96732f3c412882908762cce2738b318cfe3a944a84b2b8dfe2b8a48fc8291526247a58ecea510452c5e3788238962b237415d4aa992a22aa244ecaf311392c3e1fa889c960f10cc44e4af3836610ca275c5cb086508e63f3823909d61222575c8b30306283a54ac8dd11de1adc54a48439312210a213c5af1d710bee21382fb0a2a2cca12dc25b05d52b8e34588828d5f1adc3574ae1974237644b74acf88ea3ae44a84ac18cda2cac1e74ab783e630044114aa99da6171a54ace1717411ea645b82eb0d361ea215dc5230ce6208441f82bb0875256654987f712b112d64a8867e85c738ac25a42df8fce186a15dc76315261f5215bc2df05760adc1718cca857322ac32a82b88bbf05442ef479782aa056c3cb414b9546051c0a541b386aa06cc4d645cb89a2086c2e544f59db213d233fced90cfd1f1e76b87c68fef3b5c3fb4a939dae19fa548ceaf1d8120de75688368937373c24d483f9dbe20fa414cedf10511a3e76f868e9033304c40c44b5896a20622ebc5d7103120566098814902f12d440a46af896a205a1cec39d0d5d1e4e5da86ae89731e4c25c4a8f8f263882541cbc31c4127de2128490835f0a8c0d789f6874f0e9c54f4a3391322a7a45fc72b117d137e5198aa28667137c55141b983722a82196c33306591a7e527869e928b25145514a0994122a8a0bac1751876050c1ce4a8198422a6206cc1a51482036403449f19676069c5d547bf8f7e148a06ac37301a926960d28b3a8e2b2a8c51787311349152e38887150a952146252841713e11efe42888dc8c3b12dc20b8aea857337b46f7881d057218743df8aae94ff105c44c4a37916628da132c54504c91b6e35388ab0db61fec5ba45718ae22a8a53cc7070a5d263658c8bd314e5177e0ac87310bbd1a7e39587ad0d3e263251acaa10d5628d23d7c5e30f5e1e8245fca4f0d4e1ff445f47398efa1ce251aca350ec1177e35388070bbd29de477852294eb12cc24e849894e71ed461c48ef97b623ba534cc0b180920164f38804929b1ef44a6480d94d2203252fc7410db1)) (q (ReplayFast.packedGroup 6 0x64c31743d98e62261c46f853c84a73a9457188ef0a461d8c47987b509ea38ac3cc41b7995a1bc469c8cbf1a1a30446e18aed0da21c6c2ad417f952a2bb42918a8f0ec638cc549898d08110246551809103b217341b8837314821bf2048caa307b22a8c3a48a9d095213c46e18cbf0d7234340058bd5187613ac26886e91016050c3ad88f50bc61b442f6872b193e32b45dc86f11d4a306c2658c271c561e245ee8441153a0224254872b0ffa219c0bf8b551282024454f417f8e922a7404484a90d7232fc5ea8c3b09d613443748d0d1772306c6e186f1028632b43958c270f122f742498aa31c56002c405849707da132c3f284f10eb623d42f186d1149e210c72a8a9f1bb203ec2da84b712de18e418981b710820b8c253849d0666136c0af850f0a16317c40d817f0b56094a220ceb90a222e342208a9f027618e4131804a8a23370c24984971caa14446ec896e8b57131470b451190822a545c244a99546030c20f80bc884f26b465f89dd084d02f655182811122073405e44278de22d72204c9510d1e102220cc89f05021b4a204ced30b8e0c0a1ecc41f14650e5e0e787d90efd082e34d80c30415058e69c816287131c4c633858915650cde0ad815702a6201c3d4409988ba026213ec1cd0efd078625b8c6483bf160461841b783c2077c1338c6482c718f40e6877f1771024655184f1096e03ec2fe831506260c3431f88c1187d0226048808902c62a74372878a81331b94061829b03b2164c65e86c70131058e0b181990fb2132c4498a9e82c7106454f4089811222940488a9d12d639542d58c9f0f9a2cf453687d90fba132c54f8dd9154622640ec816304fa38546e18749195a0e4c65b81b70de232fc2198c3b17e61e4c405885f1c561adc75281a302a222ac5c68811093e309c0ba887f07c22fbc46e84270575068e54e81a3106222fa13ecaa303b20c7c1f683d9072e136c52583710712144452086390df6127413e881b155a0ff45ac85ef067a0cdc2fe4163954622944b58409131612a4344856912ce294465d81628b571e2c04845758b8622944b58c750aea170c452896b18ea22343be8c708aeb1cec39c417f9b860f845f788dd0a463a94590896f02fe11a227acea518d2254433f84f50876171c55b8ed2881714f4376423d8ff616aa048c089012208f45178a9f072b15fc5998898847b0244551857f153d05fe5d08eb91c6611d40bf40919c5639546e180911c2a32b41c98749197e1bc4658840b0dd208f45368d39178e1ae454e808916c215d431e86cb0d6e29845338a2f153e0e546ec896f17422f642918ea51a1a002c4058497095e2c84061896b1c662c6448f86178e62156c22f82a30d8e265450e86eb0b171dac3b785688aeb32fc65683930de232c46868b5d08c50e5652287311bde1b6c1ca8bfd0f4108f63a48089012215d475c84751d4a39546e18cbf0d7234340058cad07261bc4658840b0dd2202c5ea8c3b1772306c24b86b71c2a2a744b588a5047a1b2c2578b211bb225bc2c58bd90a4623fc41f843b0faa2a4c41a8b191c5638ca2eec6c910f1173e24b8b888b17293c5d088ab0caa22dc2c187d90ced160e6e18ae30e9232fc6568bd51876050c3788d0d1a72304461345759b8632fc35c8d0d001632b41c986f11962102c374880b17aa30ec5dc8c1b092e1adc70a8a9d12d6229411e86cb095e395454f8dd91c5611a211eca4f0d7218f469c823d0f9a1d6c3ee86770f5e1dbc3b98569113511a66e18a9d0d9625bc0c2cea51642237429182bb0ec63b34767882513aa120c41f8c0b08762e842c1417f963223fc41a895881232f5452786a7011222940c28aa3083e2a744b58a9f02fe3ae407d8639012216d425387cd0eb6299436187d914d619dc18a898f0aea1eac3d883950a7a24ac45f89c7192105fe0c28aa3083e05fc395838682ff1d2465f8cad07261bc4658840b0dd22f5461d8d0d177221fc6e18dd907c21ae4005880b092e050c52786a701121adc71581851546107c54e896b1d4a39543d783870f9a1d6c53286c30fa629ac33b86d10f561ec41ca855d02fe11a44b78bdd0f12309a0bfcbdf0bee27d429e817f0ebd160e3ea8e330bba19fa1c3c387154511a640b8841162906165368b6114c2299c2348a0d140e2a7c3a480c30e621ebc54e841f0d4e061435380c30ab6117c5af81a7034a17b42b141858ab6117c1518b5f0d8e069450e8c0d0bda1eac3b7876b097e01a430b81850dee08ea2b1c51500d2036437b82c70861082e3d68281041511a665683930e9232fc3788cb108161ba45368d39178e370c35c8d0d153a02245178549133a11a461d8bb90c7a124c0a18a450016202c24b873114ce29847528e550d6e1ebc54f86db1bb225bc42082e3164238ac46e8523123e2c647198a8315da304461344698bca31c2044c089154211a40448a6d0f1511a655183d906e20dcc52086fc88c32f8445f422b834a290437b8001058e08ac6384419850e066444c81950bf2108432b44158d4e1cc44038205131616142c58562852313c428a84188113022454f40bd938609ba044ca4f1b861d2465f86b91a1a002c3588aa30afe32b41c986f11962102c374880b1caa38ac70b8aa11d4a2a7404486b11546107c55084f107da03ec2da8639062a0c4c18684a7093a0fdc26d850b0a1e0a443e68a6514d6) (ReplayFast.packedGroup 6 0x28bc1ca4061916a064a024c00b013a012454f82ff01222f52024c00b013a01840248aa308560b3c27884a309de068c59d86ad033e0dcc27141a3834e06941338332833f2a8c2158309060a29041fb86ad08b2136a024c049013a002c54f81591546292c32881d9188e005c447415980aa1582048caa3083e0242024c00b153e027403088f50bc6293c35382ff15460b3c278857f0092107c2518c7319ae29c43594151995a1b3a04ec0610fca1b0c0ac8aa31542076420f88a5063e002c251819f193e2a7c17f857f0c721f141318259096612ec0a888010fa61fe43e8880310361744025893f013a2904162832f013225ac0d686f3098a261c51a82dd0dc10546550815900c22a7c0058aa303b2067c20f831f114a128c0c282ff0f8a18e425d84b304c61d243618c9f1036068c0a8815507fe1c4c0fc804b0e1616242f6809d0d460f1459641a38e921b0c1e7852f036e17cc3cd81a2836f098c00582ff0e921b0c2518c9f009624fc2f6809d078a154c520840500020b14098832f00b209842ac41a38ca616120cfc3f1095a25e20accaa3083e002c251874900c21b0c3fe8aa1030a0e640c0805915ee22fc4528bd511ea293c0ac85ed153e18e41318ac3080a2dba0c2cabd0d2505d645285e082c71c4c38341038bc61e7a057c527015d01b609e806c815f01b417440978b422342030caa3083e0182048c9a513e101b601f835700d901861c3806080930bfc06183e915460b3c2ec87c5192a0cec0244089900e2bdc53c40618e9232fc5518a9f00162ea46568393196e10cc0308dc5031e1aec6ec88110d721bc417f8aa10d6e385469c8e5509461f1463e84bf149e1a9c715849f012230ec0618bf30f161e4c2ad8d0d178e0a8c5af8163079e06042f181030bee3a940444091949e2294403898b0f2e190a030c00b153e0bfc0488aa11546128c20f82cf0e8a2cec5508aa309e20b3c20f84a307d2069c0d2851500c213541d440918f162f5435b8d390e9232fc61d84eb09a21ba45e380c31a1a2a8c35c81631bb22fdc10d819f043a107c00584a3153e0bfc0a186bb1caa153431c8ba90932069c0d28e2b102a024416787450a2a01245858096812338ac3a48cbf195a3ae435b8d3909d613443748bc70de2343455186b902c6385439b81851762304461340898a9a2dda024c2ff154613c4167841f094618e43e281a7034a145404b85cd109e09741a08049015e2642005c00b012202240f34091811202445508a9d001606dc5518c0f098a1f9437286c3114a2184431820112d6210c0d18749153a06dc5518c0f0de232fc6568393196210cc04480911542002c61b8c3b17e61e4c0a184c50fca1b0c4528dd910c22b246138a8b0d1205d42b48bbd10fe1c441058a4f0af9068e14281a30aba05442ee41b7954606dc0058a9d01222a844b580890e9232fc64f88a50c7e1de4613840518762bcc0a1829b08ba2d9465686f1073a05d443f8a9f1bb2229c5db820b9b861d2465f889d15e632b41ce880b092e024470a81b7001638ac55086b7093e0f8454e86e51caa3a942d78eb9057623745f788ab0caa22fa0dbc0911542229400587fd0e562a8c54e8091154225ac04481b7181e218443186c30fca219c3138ac90d1215a4512877313d506de0058089153a0244550896b12b61f6c31f87490ffa1cac353875b0b2e261c4c488f110f220c445f818113ca131444041039c2a1b2c4b78e15154223743f8868d0c81002e0488aa101121c543c58a9d01222a840058089153e25ac0818c330186185a005c78b018609f40488e1515421adc6e18d390e9232fc35c8d0d001611945ea8c3b09d613443748bc7092e030c0b186cb095e376454f8e550b062f642918673036e024455080890d6e395423a8ea511fe20fc18187d5152620d458c8e2b1c6506de75c8e2b08d1064e2c087131192077a0bccbf3047102460c980910112079a0afc1d9083e12dc28989830012290427e815f02f211aa0c9c78b153e2a7404481930642030c3a48cbf012234e40a18dc318761344583846509d61ba45e384970d72343461384270c7a124c38a8e170d9606dc0cc8a43117a1cc4382803b0e620aa43ba863104ed06de52188bd0e621c145168a9d184e1c5470b87af1a1a3a941908c3b1b86395465686f118221a2c57182e311de2c842918a7714e62a7c3ba8a1d10121b6c2f341938f162a7c613809101121cc47528e550e92343435c8bd51876030c0b18dc302862a7452187af083e28cc6568d39197e1bc4608868b09d613443748bc70926002c232849709720b8c59085c3063622f40c9809101121cc47528e550e92343435c8bd51876030c0b18dc302862a7452187af083e28cc18d86a7117a11d47158dd9036e094c70b810308121cc410584190dae136441c4409933a26c42ad89ef0546060450e870b0dda1ec449542538e922f540a18cad1a1a34e461d8cbf0de2304434584eb09a21ba45e384930d72002c232849709720b8c59080c30e621a9c57188ef0a4623fc5398799106a2a4c34783030b8e3b4c41b84c71c7e390448c845f0ab61b1c1518a1d0b162dd20c9ceb903261d245ea80c30286290c39887af187637640db419384a62a3c70b88ef12d6040c291876311e6064c7158e32832726344a8867f0d1e0c0c2e38ed31d9a3b3c5ef89d11346268439183d912c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e615580b9052d07be548867f163a033a0f3c08d051e140c10141db85460a6c50e4195894a065437b88cc83b32a4c567867e83af2ef42d389230a95074e5d881d283ab376439b41d390822c2425c41b7902a27cc40b41a391ba148c3b18a930faa10ec3fb882116420b8c4f98818832712ec61a4151997e05420a6c04f13f504b66ec8bae823729ac42140f9979e03e2067c68f019d03e654989510d1e3b4c067c5c7087502660d3803080ff0a541584061976201365718b09174101263538049153e0c3c0688a4f00c21eb4026828703322f2c3958677032e1bec0eb8b62809b01840248a9f061e0134551809900920134551841f034e069429b807e81332dcc54e86e510250136026806105ea293c0248a9f061e034439880cf034e069407c85371722107c54e81ef0132106408d86d704ba17b41608b4081f31cc454f8049009a1004030874917320c3c06886c7034e069403d8aa1110e0a044d08af70cda0a8c3fe805904e604b415a40cf8e92170c3988a9f00921004030870f149e1a9c18780d10c0a16d437e811b056a17a402c82650d8a1c22026c0610e1e1eb40248a9f01a2201c5ea869f036e081455181cd0e5e107c149804d0b7a0f542aa88b480c32a7c024806115460c3c4bb8aa1114a293c3a480cf0c0a2dcc54e896b01f2053439587fd0d861ebc0c08afa829b01240308aa3019e204a07cc0611546012454f841f019e18e4250830f0bfa12ec3a4860514ea100406889771542229452786a703b229bc18f87fd0d86206c0c0859108c217ba067c061154601240d381a5083e14dc03fca4d154501860248a9f061e1cc40308197186615fc0ca835f0445018654f804901a222f4353830f0b86068c100860500c2107c4bb8b7315422a74517896b03ce1b0c362859304ca18042b282ef0bd2074c2e282a304e219242a08add019e0b4c29b83f7167e25242a84061953e01241878201117a1cc4527807f145e221c38a8c55133a212c63f8a9d149e251c4ab86ed03a6018203fca9f00920c3c10087490c0a068c2e180d1117a1a9c5508c5703de0dac10581d500fe1b14132814d13dd01fe52787490e62012454f8201061e2a840f78c5706d6034445e8605041607543d7836f042a38ac6568393196e076c0d18cbf086608bc69c8bc71972385c6ec86b9187603e439b85d700fe3a9475c8143177638cc11581930302129c1518271019e14e2115ce2b0bee1be45a8422380f62a820eac0d10536075406785f8842b0564624420b882a2f52100c1a3153e012445e8731149e0c3c36381a7034a01ec5508a2f18aa079c54e8b9100922a7c18781a5034e01ec5508731110e267438a88bd149e28bc62a87490d8e170c251894712ae1a4c37681d307120b9a0f3caa1145e1d242e186a700922a7c187896b0dd6064c4ec89d7066208f41c4818104ca2024355864c836f291c39885eb066d068e54f8049061e12dc217861d0a9a17f420b8a9d0d8e069c11d819300f61bac4b58aa0823b11bc2ca40f99a7218f40d18bb8813b0c1c59d409790020ffc560811c81231b0c400860a810725fc5de404d95460a7418781d901a2251420f804d09da29d41fc8aac80ff2a740598b3a80f7147462b40498092002c53681e680831c5c036400b801602440208a9f00921d24521807b0e621ebc0ac80c30d4e290c17f82cf07da128c340841f0f8a31cc3a28b3b18fa12cc25d81a50a2a01fc04e82db06820cfc359853b0c9617c40c0407f883e2cec0d28515094613c416780c307d20fdc29c808300fe1354493407b808207640248a43117a002c54f82ff01220b3c1f6841f0f8a2cec25984bb034e069428a804d012e0104048800b153e0bfc20f8b3b034e069428a87c5094607640248a4307d203e4064879100f615d435f40f9834e069428a841f0092002c520822b033d025e0618a4b0536025c40d82fb05b60d04153404180162a7c3408eb901220bfc25182cf0e8a1d2402487310d72010435d8cbf195a0e4c3788cb1086634e407c8e5502863764408878b1a1a085436c8bc7187606dc5dc863d04020c6c1058bb11822309a105ce2b117a3ae475286a70e62170c0d688411d9a3b3c5ef866f176e0b8c54a89d110562c84291876311e620a421d84e70cfe254458c8e331742385c38a835f14ce268c29689a107b223546338264840337647158ea51b8a25bc0fc8841176e0b8c54a882b1642148c3b188f3105210ec273867f12a22c647198a83179a304461341f987c225bc0d641b78d722ee431e8dd917ed06b67158841152a0b8c5d641a38f163432020c199001612ac021809107d2012454f82ff0c721e0c1ca819504461084206833d008225d20cfc4a305fe0b1404e8339065d027600482c5195d02460488749100e2a842f280490e6222c4517800b09462a7c17f8681148a1a9c2ef8c5518fa06144f440918f1634e43a486f11876134465f84eb15422a7c0488cad17e61e4c5e3804900161a045218eb909463a9435b82ff116228bc70a80f91caa343435c87310d4e2ee46ec8cb918aa18f45fb84c1030a31f4257823d013a2a8400580490e922a7c06184a305fe290c4588a2f0e62315463e81850f5e1a9c0e6855b08320a8c0c08a1d0e162dbc3d887730a3e25b4495409d8e2a15245308a671c5623742918bab1d9a3b3c5ef89d113460f6466440918092) (q (ReplayFast.packedGroup 6 0xcfc54c8199169e07240e584a51812225c54f433f867e0374551433f894a03741a2833f14da291c1a08a88868b22f406e8aa2868306644fb433f861e2a7a00dc01b0042008c1134339894a05ac66e8250819714bc06582ea866f2a8428a8a54866712f454f425984b22a8a0fec6d503fa14240e78704864314bc1db430985022a841848218863f0fec5ac431b917a2a8a08fcaa10a0a02340ce86d50892047c1d143119886149a185c741148e1c12180c28106010c26046825286071b1c361826e83d733e40f54089914a269c5f0854b01110bee1f089e085bf10844cc429d801a0054489426d81be1f7c137411d917a17ac08e4247874a00ac5888a3884431b2c5f78aeb17b90826424831083d72e84366806083171d34173415b8a8a26bc50b4155854620042ad410f92fe0bac34e852482071bfc03040dd81ba2a62075c2a30fa6156a06eca9f080203740818049039a03ac434828104420c2c1e583dd07a213cc0438abf048e2bfc023813b083e24cc35387a714ea0ac402540eb82062a7c1878bf907a201240e6841f14a62f9455088a908020374075855b052a204c363815b148e307c5cb8933081e13cc08782f50e1e1a6c1ea81af0d7a310c1a4884901e60ba4669812f06ca17b43a981fb041228541a2410f82062a7c1418a9d061e2fe41f78049039a107c5298be5154222a406e80eb0ab6204c0d381a502b6291c5cb8281021e243c2f18a231092055464b8929071d0556550890f161a07ac36a876501023392087c10302b6012460f80dd172e03ac40986c70ab60a541508a9f05062f941878bf9021e0f4454e83ef039a107c5298aa111521004499840f0502076c2cc8a750bda2e1c1588907021a1b545208169011e0b04558889a821f2a8454e830f039a107c5298a471266325c3a38a150e8618bc08780630d4e0bac112818b122e1a4a087c3d1153a0fbc187841f0a1612dc23689810476043c169845081d7040c16f81030092073420f8a5302b61d0452380dd183e2e5c279828102aa280c50080eb161a1b0c54f828308022f941878bf9154225ac16e829d00061c4c17d826d096e11c411d81df0cce05b43bb87cb089e18440b080ad04850bee3a083510cee14a425f8531104d0a76550889b05d6023c002897301e60ba43cb829c85bf2a741418a9e85bb1a6c3de87a481d7040c02481cd083e294c0aa8a011406056c06e8c1f172e13cc1408bc90f021b5447c834b0102059454f88330d86023c523840117f203ac16e82df03be129c19888cd06a10b7e550896b15ae1d0417585e30b2d0b76361874105f505560818049039a107c529815b0e82291c06e8c1f172e13cc14082df0d860c0c0aa8be5153d05560ad81030092073420f8a53148e1d0458682df0d8603745cb84f305022a84454874f153e0c3c53682dd02a605542c0830906361604389874111521b0c20f84f305a6234c4dd87cb15d20584601431b907a07fc0b686dd0ad210e419887e30e461aaa184c15502a628ec04781ff02da1b74253885485bb2a844b58b0d05ba32ac418894d0e320baa181cbc90daa23e41a58aa1011e02040b288a90e9e28ec419890f121a2424485897f177a1f8c54f840117f203ac171852f05f723940fd8663132d0b8e361858103be10e437383310a7a170216fc1030092073420f8a5305020774252893515422bc4454883c85bb242c4a687190a5d056e0ad810305062a7a0adca9d020601240e1878b0dfa13cc0e68281128a311c60f81a70ca2013c18b8265153e0b040ad8a6d12d62a340d880c482070ddc1bc8a4102050ad60248b350da2021c09d8cd1157d0a1e3f3823c84d701cc0b484d68207040c1878a9e82072dcc37e80dd103e0a7c409826b05460db4550837906f60ddc54e896b020610dc5c586c30301040e08186050d862bda081ca4f0d4e003c02481cd050213cc0b282870c76023c56b889b129a040a135c0dd103e0a7c37e82a310260db4550837906ee14dc17682b50d4e293c4198a9f00aa00c44ba8a9d0d8601142c7896b115a09ac3a8818b105e181439e8af711090ad606e881f053e1bf4151881306da2a841bd81cd062a13cc2fe841f0e4a12fc3618af7056a16d454f42b5947e1a9c0c081c712862dba0adc6c302360c541bb82c10002290c02484f3039a252c4a18955126e254c068828110c6167415a8a430bc202440ad886302361b0c2ce874f0d0a0a144f286ab166e217431742b588022fe4079872700b20144546873f0cee02d43fe8c03132e0e6415982b718790ac6049810b02422ab2121c59d05d22a340b4863b148e1ff412187a30bd2289214ec0510e4d0a5e5368741148e0a5c54c808d00920a043ab89730a1222f43824297852e1ff43a08a47153202345368505133a267c564828102d2219c0df81fd048619da14bca99148e1d0402482810eae08c2149cb4903c10a3e0248a98805f00b4017883a831f2a746e286bb031e2042143c91b152e0b920a7c16d029d08fe4c2835d047d05e61a18cbf0de205e213ec0c310e109de1c88c630de232c2132caa1058e17ea12cca6d13b5094e0e488d8847b33e4378861a845f33e410d839109a2318c65f8cad0de22fcc16f422b86b222bc0248cf88447101c3f786b919f20e4210ac08702760402105ca9f0d960bfc6e1420585461ff4139420189e6339a039c07319c5) (ReplayFast.packedGroup 6 0x37454e8ba30f1504760168aa10a6a0dcc0048c471531046664f8ba3103e0c2454e410d80922a62075c3110bdd037e52189e71019033e54e83db0659011e08c8612805b2a7c25b802d062a04740168315198a12dc217860910c6218454c80c3148e2e5c05180471c2a0a4428a841b1482036417785ed0bfe18ba023ca99018600b418a80dd096e10ac5a58c4d019e04f4023878b0536144c5428ba30096002401c8c46808f0144001886310c2028c0618b97148e0c5445480df01d6012409e886310c2028c0618b97050207342f685e90692012c31783fd08060a54350898115b2011c0b6810c81d707ec07588ca819f00b4431886108560fcc54c80c3172e291c18a84b70d6e2d2c62688a9019e334c4db8162819f2a6414081cd009210fc0618b9709e612dc715885108562d2c30484a1093a3764067802305ae02b41a7844f01760d6c0b680470536144c0c9815f04d2020461640cf9d4a037472a84a31b862a640248cf9195a0e4c1c88cb718c632fc587880b187608bc24b849f16421bc45f987e707c2028c0618b97050213cc23a81cd151a283c686815117ba088446e852311fe033c2f68596819f2a640618b970946370c23a8ea5019e0ff45628403029a0a5409f8136829b128424e8a9900920a040e6842b0ea6260449982410012228436a40cf92de13cc14081cd00922a346868a0f0146291c06180dd1caa033c06180490502090c131813b0265033e69c81eb0dfe38cc58c88351526033c7698837098e1a9c3cc81c7056a2bb208ecc1d153903ae5f3854281bf262c08e40478d4e095c4dc402d953e09b46e180df187603ac2688cbf09d62a640248cf918c6053469c8bc7039a2da4656817909260a0455584f31c561e2c6868151160e202c24b80c30ab60a8c18184751d4a1adc06e8a9d12d6395421584b7005a000c4558713102a2c840be8a9d11561adc6e180dd1caa0734518804716061bfc0b6868b0972077c46e823b0a460c3447f80d91c2a2e847198b19106a2a4c0678ed3106e1d2c263417d88e20ea4253878505a605f4294402d86d212dc13680df01d62a64024814d039a1e2c52382811556069c27981a50186156c151830301ba2a744b588a9071228445028963080a0e9420280c3027a01441a48cd10bda14bc208884917ce0d1c37b802d0cbd0e9647483a5078a04ec0238cd10a5e0bac41885630c0d0f1654c80c3029a156c1d283c5153205343a1826d153a1d1c06e8a110c5625ac4548963142a2814061855b05460a0407581cd00920c0c279842b0f2a23c447b8ae7014605cc2bd899715be183c25387570ad50f16523838e86d312dc54c8281039a053455581a5009209b454e896b08561b5447c8087010205a452086f700120b0421882d904760ba4169834f06d21d721d4ca9d03be248437143a5948e178c1c74389948e2a744b58b0d05ba0bac41888771366277c2f68405069223a450e414d81ba09b40a68a9c84db153454f418792fe0b9c2c4852881d7307c54c40df81be153454f40df9316037454c8281039a10ac4548a9d12d6188c31f89611422281c06f826d0efe03ac36381a5034e2a7c0c380dd153a188c0e68a990502262c454896b12c209b402481a50d8e28445098a9f0dee13cc5f4816d14b614ac4f14187896e2d9c1c485130d220474669818713c50e2627981cd01ba2a644548a9d12d625843118a07142227fc5098049050224cc004851519162fa40b68388872b012457f84708713257454e896b11c6077c175869713c6211c57343659316264a0b1c16315ee0c821a0caa107d20bfc20f84a3059e1acc3a281f5073d0c2654f82ff04c62dca0dac50d0799027604e87d7013a073c5a781a7034a06d428e8a9f061e315a0dacaa101ba2a8c04e81b5129e25544ab894906122a8406e8aa3148e037c04e81cf050209cc1518a1f169e1b1c4a7894902e60d44294430981462a8c52385450ce2211c1a042af8f161f5c04e40ff8b3a2a8a069c28116a5027604e80dd14862a8a04ec0ff01a6253c4ab804901ba1c7c212809d034e0c2207fc95701ba21d4551894f0e3e0d94069828107120cfc67c82af195a0e4c65b8cbf086634e40948c63178e087475283db01fe153454f40ff884a02740d281a715460cfc378830701be32b475c899f133a278c3098b9301fe126c5db8e2b0d6e2a7c6ec8b250d76074c0db8bb11c2a0e521cec13d15350e565d0835e8713189c314854486cb034c183894f12ae06845b984a30c6e1c7a069c94f12ae0374551871f01a60d921c3c51d04c9034e14081a101a50d961b28a9e86df1ed426442af8de232fc65683791a72189461d8c2702860aba1b2c957129e037455180df067e0c3c024828119f20d9469c837906de0234129878b00f60bb40d386a7139a166a1b7ce151542370c19f8cad072632dc65f8b070866012467c8c6310160d9469c8bc7092e1bc44ab894f01ba3a9438f8aa309261b2c4cf899d184e278c61d861302861e2c3458ae31a1a1abc5cd848706dd0de63788cad072632dc65f823908c50dbe5508e2b0d6e38cc6ec8bfb14ee0d145768aeb074d0db64b781ea86cb255c4a780dd0e3e2a8c31386290a890d7e71586b717390d5e485854b0eaa1aaa104c6a706a21c2c35e89e504110d46389870f0dd90d2609e8aa4868b2a8470a86b709850d063b68904867f))) (q (q (ReplayFast.packedGroup 6 0x69c1f68bc90a2a1394085807d0a4e206c1668cde80fb013c06e80af01e625ac45e81191532002c0e68281060601a40168b7102da095c3178963080a09bc0d28a9f034e107c2798a810ab60a845e4851509ca042c28c851b049a0a545cb8a4719a201f41868a7513da151a03ec0d900fa17b412585990f82281450a806314b6061c175411d9c2a1b2c0f586af17362c842918763104a047406e8e55027a04ec5db80f9163238ac719411d823a02bc0278a99005a3ae44b586b7039a0a04181826f00d22e5c20f8ea505a6048c186869303020f3c2978cab140a2804625412389e6037472a8281001629047158be91c66111458c8ecd01f1047622a844d02da095c317862b12c6101408e8001061a0b9c3498110823b290471580811c662afc58c8cd101f207bc6058ecf098e274c24085ba822305cc1cc40f382322a6402780dd0016107c27981cd15020a0413781a5034e0c0c2ad8069172e02bc45e8a4715420fb45e4851509ca04bc3a1862f02220b1c22a8abb06c2047406d80f3077e3342088c0af009e0374034812f0e8618bc20f84f3039a2a64140826f034a069c550851509ca002c5e4855b150202dc14a82a107da28dc02f8dc319f234e41bf8cad187605e465f83f5072632dc3748bc71c2e1b2c0468b710232124c68681510252125c1818b97117a39547528a4701b201f471585ed02220494091881919a22c8462f811d11ba0b4c16684450a460ba476688ff000603b443b8a9f1bb226cc2d4896f08fe0d1c37f846702fd04be20f804f09e6073454c828104de06940d38aa10a2a139406e800b17920fb4540855b00d22e5c52382dd023a0b1c0278069153207345cb8281154209bc06c85ed0b3104760858aa1054213cc54c845518c22aec1b080db0c3203c41dd8925077a148428c41199532013c06e800b015e283450881191422283402780dd14ce29840e68a99050209bc0d2800b060601a45cb80af117a13cc20f8a47005a25ac2fa8a1d13ca1a4c54f86f701022afc16e87b90f862abc29e82b682332a8408c8b71029e18ba08cca11141a2a6402780dd0016107c27981cd1502017c140826f034a069c2ad8069172e22f45238aa107da2f2428a82dd161a046416982cd058e036403e85ed05d21e84001894d0b2a26cc4978876823313cc54c845515760d840fa80f10006249412d40b7809e073454c828104de06940d38069172e02bc06e88bd09e6002c2f5869110b6262c17380011482020405b8a110b3102de317847d12c62a841f58515016d017e54c804f039a0374005841f09e609ac2518281060601a45cb805f153e1a9c0c2870b0e2e01b408c81810d4e291c00282cb1396115450a8481138104661748b94815f013c2798a9901ba002c14081cd083e291c54e84a304d6046450a80c3172e0c0c02f8a9f05fe07443538185044a1c2c1798717015d046654c80c3009e2a6406e800b083e2a742518a9f05fe31f40e881cd09e609ac45e828100d2291c5cb826f0232149c3538599030a12642f6870b0b22067c09780d9080a0d44550411980d21b6202fc04f039a2a64140826f034a069c06e800b005a017a027ca9f00d2291c3a084f3153201243618c9f039a1ff420f86a70aee053454c804901ba29b403487410d861ff408c804f0fc21fac67c8d0d184e26b44578cbf07ea1ba452f8c51047a30ec3788a47117a050c2bf8cad073637645fb82850aee17b435381c702361cfc75c8b0f0962087472a84f3193e38ac20f8ea50d821bcc15a8349130e23c44fa8e41036e2c8441081550092037470a8e1716e2047431541558e6e237429180f9163238cc5d0806112de19f46e18b0109460bfc42a414d953a128c0c2830904d624e40c085910c6904760b6854e823315fc03480dd153201243618a5f148e1d0445e8a6d0502327c0e687fd083e00b43408aa1153a2dc40468bc911b205b42bb804f0cee17b436087e1050a1bcc3e1838b06921fac4c386f705c623a2077ca990402065205bc247101d017e550851509ee02344b983e91596017c1d080b70cb903a64b982468137015c2f6809b099e231447d40d394da2e8c4c58281153a09ec33c832c81332a6407780e902822e7c36a406995321bc406e810d00d230ec0e6829b153e09fc3c58c1f0286035467c821b072232b41a18c630fde08bc2588099154222a408e804f14da2c4c37e86c710be030c14081930d6e385472a8eb91d4a107c27982ad021238ac6ec8cb9093e2c840698405114e2edc11388210e6e23742918a7501f22c647198ba112de370c06384a318e60b2c35387fd08aa164429d872681a7037408684f3055a01a43c5804f14da217c04c8aa11152034c379827b065903566568cbf0736309a04cca9f00d2035427b810d039a02642028a990502311c4538757086a002418682bf044d026645e80d301aa2a6404c841f02be311a069c0dd153a2a643c58a6d009e1bca034ca99083e053414080c30ece01a455080d3148622a42f08b470d8602446398ac081a7034c17f8a9e81a722a40aa8281039a09bc36383ff06ca31cc5604069829a22f44c580690022057a034c281039a03740868bc9018601a406e8013034a034a034c069001a069c069406989ee0734172851500d2084c27240d38232034a0afc3e9011a13dc00b8009066e0c1442982c310920eac4888c88829b) (ReplayFast.packedGroup 6 0x1c551419f94da2a8a0cbc2971545065600481b483270c84551418d938a2a8a0c5ca471545061e00481a282ff002441f417d94be2a8a0bbc9ef154505ce5368aa282e30edc551416394922a8a0afc6911545056e3528aa282ab2c6c551414f846e2a8a0a6c27b154505161148aa2827b26f4551412f97462a8a091c0090af10486004888e823f2cbc551411d8d822a8a08cc62b1545042e56d8aa281f3159455140f3943a2a8a078c59f154503ae3008aa281cb166455140a381462a8a06fc00909c1036651e8aa281a7267455140cf944e2a8a065ca2b154503165058aa2815f27f455140ad8e862a8a053c747154502665338aa28127298455140918a9e2a8a03ec99f1545018e5d0804e800f22a40318a9f14c617843618801000e290c03e406381222a744b58069115229b40048a9914862a7c03180c5114e2b342748bff0461018e0048a99009233e461d821b0722029c2688c630fde02446e1880b00d22bfc0df80990a12239c6518109153e3764752829b0286024c14086f1176e2a34031822f01aa02b4636825307da1b540578eb903f2395442b81a700f502b60048091153a37646e1806918762a640a180490de2029c0498a9f013214240df8281151a018c06a896f045e2bfc5db8cf904360e442688c630fde202c4738ca3021238ac75286b7193e29b470a849f0e6e23745d084871c660d7c5fd8eb914ee105c25b8517072a0b5c58c8499015a0d3c72a84a1089e0b84157840102da1b540758683011e020402c8c4704c20004173859d15d102be54f84b70a2e0b5c170834e80c7018c0cb86ef0671026600488a914da0c2a048c009153201240348aff037e22a45368281153e02444b8896b065a05c4284830a812300240348a9f14862a640ac84a300922bfc04988a9193e29b404c80af0e9e2b3463c87010462132c513899d133e1a4c564862b12b613a44af828505de03dc4358873156a24ac29e809105f20b142e440af80d22a7c52184a30d860a6c54c804915fe06fc04988a9193e29b414081d1015e14244738a8d065a149c2678003114e014403683e9065e101427482a70e2e0b4c3e88845064a0f5406540af8132128c05386c3012622a4536800914121c04212899d0fae1f3c349859d12b605dc38186a681331d04034800915322a7c06283db055e103c08d8a4309461b0c0248aff037e024c4548a6d050231e438082850462132c4738a8d144e28ac5ad8a75019e133c16584bb066a1134022809903522c8c29e8412814f298c54f406980d2298c54f40698e7e15dc2f686a70ffa1b0c0538a6d00121bd44ce80931152052c56484250e8231e45238a990e5a2a7c03486a70ffa1b0c64f80490502128c5c986930732060438589cb0b2205dc38b800501ca02ba034ca9d12d605842bd82610d82016456182630b6a181463f8068815f01b41748ac304be09aa053ca6d00121bd421280931152052c3a080a714c62a7a053c6c30ae2180454e8b4d0e59024e536800911622a7c58987d70c52189c0e040919236128c02482e50dde059426b826b19ba0ba203ec58d164e0242034c5b71395001e52f8009000e187c3ef87d70381001e45488010d86298c1ff83651316298c3618ac105ea2a640248aff1152290c0df898f02b6051406980cf0c0a066403488a9148600243618ac102b6176c5158a2710021c3c29489e50d3a037c1ab890911ae1f8c59486870422001c32388c3031501a63068b370b3a2722031ca990092072c629405f8a0a295a027ce2b0d6e2dea016c973182d002e4b98c8280132a6460f8a9901862a640348b9700121a9c2b24009809e2a642ad84f301ba0a040e6800b083e01f424e84a100c6002427280d9153e018c0048001009e073454c828104de01f424584a701ba002c181837f015e22f4279841f12d603c403e84a1009e2a642ad8093083e13cc0e68063001213940908a37093a0ac4085802d1d720374057896b0d6e0a04137848b058200542538d3900d232fc0058cf907ea0dfc6568393196e1ba45e3812900be370c24b8d0d115e0c0c5cb88bd1caa3a94523881b07fa33446ec83e11c561464053896b0d4e00040b6844904ae0b6c31782e7144207da053c8150a422dc40ff8b031642029c70a808f01422fbc56b88dd15de148c31e876312de20945d08e33163203e40f98bb70bc20d22078c429069630bc5e4808f04ae0b6c56b82e7144215ec64340d989e62a840468bc9058e0e8c15880f106c102de45e86910319018e03e849d009e073454c828104de06940d380dd0016156c2798a4101022afc04982a101b22a7c752804f01ba395402f8dc31a7201a465f8a99001633e41fa81cd06fe32b41c98cb70dd22f1c14084f304de29040408973016e30ec0bc84930252125c715807d0942156c55f8093054228dc5cb88bd060637644b7884110322c840578be902da095c3178d0d02a2110c76684a703be291c01683891d7228445028a1500c6208423f86ff02fd03662798be908922a844078515023e27b203ec04f1a7201a465f8a9901ba002c67c83f5039a0dfc6568393196e1ba45e3812900be370c24b8281060609bc5cb80af117a13cc72a841f1d4a291c6868a81016e30ec0a88bf302f2124c08c80f3005a1adc4b58eb9153e37644b7811d009e2a642ad80dd0016107c27981cd15020a84140826f034a)) (q (ReplayFast.packedGroup 6 0x303c6568393072232dc6318bc70112343411184650172037472a807301562a8401c8e151b8634e40868cf9181e32b41c98391196e318c5e386cb052e148c35b80891a1a088c2328497052638ac75281751bb2090c498826c817330ec0a880dd1caa2a8470a86cb052e148c75286b7092e0a4c5908e2b048607547668ecf009e12044e9827a811301cc3c58a9880e7309c1aa80dd021a33e41c887ef0072370c54e80ab1c2a2a841568a991d4a395435b8a9f1bb2298c4b78cbf135a1bc4631880b017a1f9c30d84970d960a4c14b8b210a4607540278ae31742060c57580890156385401c8dc301ba2a846ec896f1caa2a7c5318ea506aa043467c83910fde26b4631880b0de232fc05e87e70c36125c35b829316421b2c14b852303aa013c5d08183083e0ab42798a9902d602e415581cd00e5022645980c9195a34340448c3b028619f205ec463181e32b201cc039153a02ac55080dd021a13cc54c80bd181e32b406688a50d86048c153821f186e2424402816d14ca1f340eb40cd86b204340e28a9919f234e4378823908c6059c65f40bd981e00e454e80ab1542022454c8d3903c6307c65f408981ba107c27981cd03e61c94460898b0bd630dc451890118d6299453587cd0fba1f6418a80890ffe0cc4319403981562a840868a99187602f454f8a63197e1bc461380390afe32b205ec10d19f234e413a8c1f03ed025e45286c3012d02ae54f8a9901ba043404684f303f2073405e841f01be0ab464f825b0242069c13c820d015607cc1c6837302c6077453186f70d862cec54e80fd0b1e1a9c08d8b8b193a16b43f587c9030d02f654c808d04b613cc20f81f3017a0dc432b40ab9532023420f80ab017a073412d80cd0241078612582528157107c27981f3039a0dcc1b8841f1532043404682ad09e61b540ff81dd11b225cc15780df0242370c17681a7153e1bdc56980331172107c6598a511c5632b41c980dd021a33e41c887ef196e318c40586f1197e107c70b8a991d4a395431c81e108863ae47668c2708c602ac24b849f164220840bf8a930ec6148c46e86cb0072085c353855515710abe54c810d011a0ab436a84f306822a7a156c2811531088668685bf0441093e67c8b1706d908866e18cf915da2bac12041e3851e33e40f141d99a1a32fc3748ca90e4232c20e8ca9d094607420eacea5106a23cc0ec817e81f733e411c836c801312244b783e11c5608840f588dd009e148c00440ef9b86012467c8b0f07ea30ec2e58c6310161bc40778cad17e602ac24b8d0d176611d44578e2b1d4a2a6472a86b71a72117c24480fb1c2a075424f88dd1642148c47f817f152620d40278ae30d9a2e846ec896e830f38ac54e8dd91b86043467c8cad07260e445318cb718c634344578c270a66123c1f087ef1016125c65f87fd0de22a644528e550d6e293c35386d90e7e165c33b81c706ae00e42f6896f049e261c4fa82b910823a940c38eb9039a096c07d838b18f5093e3538e2b0ffa298c4b58e550c7e0d443018863049e1c2c4d78699136e26a475286d11d723b3c4208186854f293c4d3429d808a1cd214dccad17e6343467c86ff0de22eca14bc6b717c50a4e36584ae84cb38ac132428d82d60a3457a89f88523054437f4287811a0b3c3a287e884ff133c0b7878c80e701cc60c427d8d6e12ba031ce1500c509ee5778b2a801320d4004426d92de2e847198b190d2a2f3c4128ea5096a05fa135ce33131909a64208a9484cb205440c86b710dd098e19f8e5484bf385c71585d683c732b41ac8463162d017e6918a3103c6017a12dc2810425095e1b5826484a7302c62f8ba4849b10144c58ab48497233c399424797ba1bc45d940e982ea29f2064c1c50ed100e661d8143073500de550808d017e00e401b80c881b3033c06c8704819303a41d040798192005403c4009933600245b541a380260a720bfc1a302fe20a2121c0090b9d090652c8a9e847b22ec54c423780120aea05ec009017903ee00480fa84630a0413e4229873a2a620dbc1b7153d08562798c791545077e21281de80ff0a0403f42138092094a108c07d18ed07ee069861483f3012455f40e1839603820f9c1cd00121372026c04d153d074e0e98a9e80c3018454f41ef80922bfa0b1c04916e1045e08b8c3a8207012467c839106a902ae67c82868153318c0948556813f02a4055809f11162a7a04fca9f06d62a841bb80071a72012467c8cbf07ea26b46318bc715321e2c68688af02520dac55086b706ee3854715809f015202ac0f9889914ba32b42448463043a127c0818e2b06d6385455086b71a72012467c8cbf07ea26b46318bc702522a643c58d0d115e02ac44c8a5d0912087424f8cad08c607cc14086f108023a941bb818b0152005c008801503de1a041498a9d1b861b1c36588dd090e3764637896f00b207ac7198bfb123e1a9c1a283c1042a07e44db89b507321c241028351128e058a0fcc97d1442184c41641039d72376454c840f14ea0a042008ea51c2a2a8439b81f907b6128c5c9839d08a212645db84bb06be2e3c08141f99c562a8435b88dd090e012470a8a9d1b8625bc0f58e3306be2fec7668ecf123e274c4ea8481090629a41a241f7995a05e20d1c1a3087507ce0688a9883df0dec46341df897e12620daca41169d01260248a988347139c00487d4800f) (ReplayFast.packedGroup 6 0x311a016ca99154205542658a3280572a6408682810c4a01240158aa10a0a0234097815b13162a7418a814d09460b3c1ba85d9145202ec01681cf0996099c248402b95322a841eb804315320a0455083d70a0a023416680370055010e514884d00862a641e383c9050201241eb840f0a0a023410188d90a3a069c2fe8a9f097612cc0158101012a24f2015c04900560404021897300b9010e0df817c806f034454c4035806a18a40918627039900d654c818b02460a3c086865b02c6010c01a8a9d053e01143798405153e12f4531805715422b0c04681970502030c109807507861bdc01b40458246132c46d8a9e80872a6401a8a9d034204bc19985fd053e0c6418b8b7e807f148c07340358ef6048c26584a3153e12f424c40258046007c1658a1a8037014c25180350842006c54c878b03a600d40008ac9153e014c25182ff046a03fc01281ef1531009626785a315322a7c17f832d023a098402c89908037114454c81bf01362b940b680250f16074c01a80011592005c00a8a9f00a6010c024811b02c6128c36182ff046a0624142828100360cb4267811d066a21b4022803f097e06a41138991000a036c02c8a2904c219b406c80cb03ae2abc07b85a510e61b7204dc0350842128c02982350136073c10a844c81372a643c5803508422a7c029804909460bfc00380dc806b2a6454f805300921e2c251803105fe199401a81650846001c06e403595322a7c018866500922b4c17282ef038600d409c8a99153e1e2c018809b000e086204dcae5013504e609c8a99000e1e2a09ccaa10502067206eca9915420234282874501ba18ea04dca9900a62a7c024878b0136048a073cb1903a9026e54c878b03a6128c11a81c509962b24228828100360cb432e811901b628a2021ca9905fe08d42558043066a133c0248a99010e081c14681cf0429014e54c82cf0f16001c55040319532069c0184025804a2a6454f82430f15009654c823702ea2a7c02b80530f16298c5508a2902ba009428e81bf15320bfc25187450c8a12f43c582a500ae0a3c11a8287083a079c145809b0a4e0ba412288eb075e039c5be823881cf2a6449d832b01ce04e2121c2cf19b508e608e8ac28273100c09c409b842e026a012ca9f05fe009401180b10b6108de54f823714c6213454c42378f162a6211aca99021a1e2a10fc0bd180d022e550808b0771085e01c853e81b300e406c40078072001a108c039167101a601c8069154501f601c807c816f00e405b8aa2832f00e40cb41938072064a0c6c0390319083601c835e83fb00e40fe418b8072062a0edc03903b62a8a100c03904b106b601c81ac83f700e45d541f9807229da0fac0390f8d07ce01c8a6d154505f601c817c82ef00e40bb4173807205ca0b8c03902e1052e01c814a83af00e426f415f8072057a0adc03902b5055601c8154829f00e40a741d3807208420e6c03905e1053601c814c828b00e40a241c5807207ea0e0c03906f904f601c813c833700e40e04195807225ea0c4c0390e01061e01c8c0d154504be01c812e830700e438e411f8072047a08ec0390239046601c8118821700e408540f9807203e20bac039118d03ce01c80f281e300e4078416b807219aa075c03901d5039601c80e4814700e405140ff807203fa069c03901a5059e01c8cc2819f00e4067416380720c6a065c0390195031601c80c4815f00e405740ad807202b2091c0390ad9029e01c80a6824300e4394409980720262049c0390125043601c87b681fb00e4382409180720242077c1cf037e1e72044c96f07c238ac04480cc81bb03741cf40e9892e124c13240df95423854365829680c7018c55040cd9c56033206ec1f508ad02e654f8dd90171033654a84ff11b90326547826a818f2f3c4128b3102fd030624f85d711721b2c57e863c817b0c3416f40b9953a371433d40ab93c2175a04bccb707262da4656408999f208e44b781d3168609a2039c90315250106060818880732a7c01c841f09460bfc24c8a9f096e3ae406e810d19f200e454f8073143232fc1fa84a3083e0bfc63e8c73149e34e46ec80ab1542229435b8e2b1c2a3a9472a857f195a0e4c65b8c6301522f1c24f80890d4e00e454c80c3172e060438580410cdd022611b88dd0e6e07dc61d8be1100e03a2039c0891d7203740868cf901562a8454f8a63197e0fd458786c30de200e417f84a31532031c20f8dd9114a1adc7158e151d4a395452786a70ffa025c61d84d118c601cc54f803905fe31ca039c3cf03021c2c2c886ed0e2e10140368b010cde02e425984bb0c7201cc656822f17e612c465c87e7093e2c84410817f15261d8c29188dd0e6e091c0e68d0d193e065205cca9f00720bfc251841f0931025e553809681132a7c340803880e72a6408682350402066a01cc2ad153201cc0e680bd0d4e107c6078cad072613cc0f988c1039a037c52880ab154232fc65b80b91d7200e4044807301562a8406e898b01de2a7a01cc8e100e602ac55080dd1caa3a9401c8e151b861adc69c810d19f22a7420f8c0f195a0e4c1c88c63178e0224686822308ca125c1498b210d960a5c29181d5009e13cc0f988c1039a037c52882ad15322a7c6ec80ef12de17ac1538be1100e2e843cf891111562cd44a6808702762e0205ec0c30ee102e603980ab0072370c69c810d19f2)))) (q (q (q (ReplayFast.packedGroup 6 0x38cc0ea81e1131900c654c8aa105020124046821319f2343400d82011a7232fc1fa8031061e2a7a018c9ad115e1ba45e380030dee2a7a001ca99003634e40058dc3009233e465f8b0f08ca125c55083ed0a0a00640468e170186058c140818b001a00540e58c5316da067436a8303040a32b414a82a102da28dc02a8dd9000625bc0bc863d005630ea001ce2b0bae28dc72a8ea5031603345d0852304221a9c71f8e41076222e462f891903e211e400183cf021e26ac01d402b97c22bba011c30f153d007e54c80bd112d006654c8aa1011a096c00f88b91c56385c0058dc3116600c40228019033232b40d08cbf003634e4002804919f20fd41c981d9178e015446e8023161e1194651849f1caa148c33980431bb225bc5d08e331632075200cca9f003200ac17280531532006401582e505aa1bdc55083ed0016007c45c801b007a34e471588b3000a370c70b804919f2343465683930722376402e88dd17de0f845e38ca903b208fc53d405d9c56385c00f88b90016370c0118031008a32b400d8d391a1a0e4c11184651946127c72a85230ce62a6400d80c300ba0a7c2dc405d8016007c45c8031008a38ac7528cbf008639544598dc31c2e37644b78ba11c662c640fc405597de37641f0405385522a8201dce551d7207ea015ca9915420124282800b003e22e40188045003634e472a8e2b116600146e18e1719f21bc468681cb18a6040c1808cad112a32fc1c98465196207644578bc70086125c06086cb11ba148c3398dd912de2e847198b1903a9009e37782e50dee0b0200cca99006e00c4550808d02c6062c02a8a99001a0044005801f117200c402281c1070606f400d803d1a72395471588b30046370c70b8aa10186012467c8d0d07da2edc166802b15322a8416683ed00460034008801f006201140e08381003202841c181bd003600f4024808d018602ec1c283b5075a0ecc06d8171004e049c24e85b9053e01740ee81bb00a61332015ca2907c62a7c6ec803b195a0e4c111839108ca0d6465186e9093e2f1c1f08bef11ba148c339805f11fa00ac14f85b880ab14141668ac7074202ec05883b5153e0c4c02a834d080a0efc08e814b120206ac317402b9532006c69c8cad1a1a08ac31e896f009233e41c9839106b21ba45e383e117de237429185330dfe2bb4015405f9532007c0618127093a0d7423b84b30b72133414f81ba80bb058c0c5814508a1009e54c80c305022ab440d8295020e009c09b404595322a840b1818b07ae01740e481cb028a0fb41668a290bf60eb41d980db013e14742288a41093a006c022405d9532030c140801b002609bc0d3805b153d0116071803d0f7500c600f80370016370c45c80310089016e54c8aa1061e01ea022ca991c5622cc0028e171542012467c8d0d1d4a0774656839304460e440228a9900922a84140819d02da0774166808d0a0a00140b1818b07ae02142fd82d1013e251c0da89010f9a1f742f18082808b395400d82011a7232fc0ec8465178e125c02186cb15c20842018c1731532030c02281a70b720a5401e89db1a72002c6e18e17154200c454c8aa1059a0fb40e581c907ae20cc51485fd00a624f2018ce55006200ec54f4031803e008c5db8ea5009233e465f8b0f08ca0fd445c8e2b000a3434656839303b232dc5e388af092e030402186cb11ba148c0188b4503f5014e2598a9e808b072c0e480450dee2a7a022ca991542246c69c800b1b86012467c89db197e2c3c23283f50396072400f8e2b000a008c70b8d0d05be32b41c981d9196e2f1c45784970182010c3658bb70dde00c41c38e5480633a9445c8e2b11ba073c0248cf91a1a148c0fd86d904223ae461d8ae300be0a4200bceb9025a031a005ca99009200c401b832706520c74191801715420fa404680c30502141464283ed1452002c54c8aa107d228a400d80c3050202c406d84510dde0d3c0e5848d04dd002e293865d0016022c27c83af00b6246c0b880a51532030c54f834f009612ec25987ba80632a6455083e9011a0a04061820f0cba041c1648a9f05fe2a6455083e9011a141425180650669005e0188a9e80272a640098017039206d201eca9901860a842dc4037806e00f2021c01b1a72078a01eca9915422a741f4832d153d00de54c8a9d15420fa4061813b006e14141678a290086022c02d825d02e2012c54f403795322a7455083e9046200f40618045052a0a8401b891b0085011600d85b880872a6455083e900920a0428282cf162228a201fc6ff1876054201bca99153a0c1455082c3002a0fa404683ed0bb202cc2518a2909f203d42284035829204ac0a3858d185100b654c80bf1845006e003801a8057013414c87990baa131c039817e80372a8400d8a9902c604340ca80350ffa048c0c586c30cee074c08d873f038a1a9c1598ac9153e030c05a87eb005618bc2d28759174d00ae54c812309960a042828a9d09460b3c1f48b9305fe198200dca9902c62a84282808d021a006c0b48233042e0124038825503f9006e54c8035197e00ac61d85cb160e13ac378802d195a2fcc3c9810d009208bc258814301aa08740b181231d4a38ac70b8aa10296071454f8dd90036030c0f7803715921cdc54e8dc302123954379825f12de2e84590824d019a38cc45c803e80372a641f4801a806f2a6455080d704ae) (ReplayFast.packedGroup 6 0xda01cc0f30f720822008cd0d009233e46568393196e22bc70a8dc3197e0fd43748bc707c2278414b86b71c562a740b1818b0f42159c4808aef121218f415c896f174238cc5fd81d5068a03c4008403395321adc715830f005e01ec70a8ea5009233e465f83f5161e058c378818b1a1a0bbc05385e90dde0b943d0809f058207cc19f80990126251c69c8cad0ace2404232839303b22bbc48481b308c614cc0f18bc7057203ec04486ff01d238cc2438aed17f600ca017c0130072067a003ca990092003c207802f039e030c140812304e60a541508031002634e4001800d014e02b40038cad072632dc65f8dc3153a1bc454f830f00f625ac01f809d0c5e06c4309403f953e37644b58aed153238540248cf9161e0fd4374880b178e125c7158d0d115e0f840558ea513c20a5c24386f1013a18bc0d88c3b17e603ec01bce3306de00ce1a281d480632a64024828106c60d9c4598109146e19642938b82805f2a64018800f00060034003802f0d8e2a7c18784010036062c0b5842502c603f40658509153a030c024828100660a8c40387fb10122db404f82c10a4e17c409980510bda0ba43d0829d0fe6047c0b684390d5500ce54c8003001e02740188a9d02c625ac4b28863031603f401986a10c5e2ba42f488d7023d00ce07c819a80632a64001804919f232fc5878dc307ea00340078007195a0e4c65b86e91016006c69c8bc7092e00bc3638a9f061e069403d8e151a1a22bc54e818b02c603f406780cb013a37641f089e104fa25ac0b584250a123a943788943006200cc35b81b10b4a262461d86b517e60a6c07d88ef090e38ac7198bfb03aa0d145768c0b05721c62019ca99001a003c0018007005e2a7c18781a500f62a6440e8943009233e465f8b0f1b860fd46568393196e1ba4405801b1a722f1c24b8e151a1a22bc54e809d1bb20f844f0827d12d63a9437881b118762fcc07d88ef090e00cc576836f0f6a075471583448067006c69c80490de2184a018ca990802006c06180490502062c15188070ff62db404f82c10a4e17c409980510bda0ba43d0829d0fe605b4116402f95320034007801b1936302454c804919f232fc5878dc307ea000c006800f000e32b41c98cb70dd2202c00d8d39178e125c06185b9052a326c04f81a3002620cc01e8d0d115e3a940a186f1093a2a7c6ec840100f60f845c38e1513c219d413e863d12de38ac14b86b7090e00bc4418e3317f6075436c834518760e9c613402f803634e40248d0d0dfe2972003ca990006003400780c303321294604800716f1003e54c8dc3153a00bc6ec801b1a72012467c800f197e0fd4430800312d6011461d84d10dd22f1c1f080a91d4a2a7c35b8e2b1caa00340a186f11a1a0064656815103ee2fcc4b781b701122c8429181d5006100be54c80030d6e38ac00d8d391b86012467c800f197e2c3c23283f5153a25ac72a800d02861bc44d686e9178e125c752802f008a2a7c61d8dd907c20064656805503ee2fcc4b781b701122c8429181d5006332b461d8dc300921bc4613861304420322017c0d314b500ae05680a7014620bc09e40298bda1a9c1cc85910047194c09a40198036066410f401782c61de4085815f0c41004601f8aec801f2a6400d89da801b2a6400181a700222a7c0ac82ed002e003454c85e901860a0413880e4801b2a6400181a702b20c4c00c82ed002e030c14082e7116a008c0d3800f001a23b2011c07d04e218140c34019953a20bc430814e802f2a7405680a7014618bc417814e80232a640018a9f14c6276a001ca9901860a04550808d0032149c076800280172a64686822a80072a64018801b004600640058e170186014c00181a70066283c45c8e2b1532006c4ed80c3002200340298017112e2a7a00bc01b1a72012467c8cbf07ea34346548bc71b8626b4457863d0d9623745878465092e127c72a85230ce6015437f8ae31c662c640ea4003800600ac54c80c30046010c656800b1b86343400d8d39009233e470b82f3021200c44ed8cbf00320e4c13b8bc7125a1e3c715815718be23745878465092e1bc465888af0c7a0a4c72a85230ce60ba42938aa1011a0a04082802f0052005c54f402b953e2a6400d8d390016370c0248cf913b632fc58784651a1a00640118043195a0e4c13b8bc7092e00540188e551c56149c01b8e1715422be40f185330d96175c75286ef164200ac571868b1c6623bc29181d5058e39541298b1902a638fc2fb8385137e00ea001c91b05ca2a6400d8d39009233e44ed8cbf07ea025c3748bc71a1a22bc018800280ab012467c8d0d0a65014e54c82810392069413740179c56005c16c85b28057006c69c816300921bc40c586ff0056184a022c0eb016d010e1548aa08083000435381768063006c00980310022016c54f4031953200642938aa10036004c0118043001a00c454c80c30502069c1388a9f08020102021ca9907ae023406182e50a3a2db407081250795010654c86d901ca17b402040319532073c09181b48047008c54c801b1a7200c455083ed0502012404682130a0a0c5471580190a4e002c6e180371c2e030c0b18cf90de2343472a89630ef22a7c6ec84051876174c189830d0dee086c2688cbf1236314c1c880a90daa09cc6568379045e054414a82a117e6082c4b78089146e07ac2eb85230ce6)) (q (ReplayFast.packedGroup 6 0x1bc4686833f160a32b465f839304ee32c45e388af07c218f44f0896f041a00565d081eb11562fcc0c98c3a80072a640068ea5000e3854000801d00422edc35b8e2b1bb22a7c00d8d391a1a012467c8afd0fda1bc40ac8681002632fc1fa8ca9178e12c465c849f0006395401d8523052e1cdc31e88af196200640c840039532128c17f8159000201241408283013e14e448d8002800b2a64000801d00422edc35b8e2b1bb22a7c00d8d3900922bf467c8d0d153a063c340849f1d72004c65f8015153238ac35b8a9f1bb2063c24f8a9d0d7605646e2801b1a7201240008afd19f2343465f83f519522f1c05c82970a46001200ac3f503ea32a43398bc701720a5a009ca990036030c0b1828103160a7c0d0820104e6051424a4011896e01ac2168498801f198c2c2400d9542001e54c804900020a04046807702d231144b981cb039e006c06180071532006c0618c811482076c2dc40078dde069c0ed85b8800702044b940019532058c0c580010036000c0d082010602051424a8a9e80072a6400680010946000c54f82ff03a2149c00381cb12361bbc162832f1532030c0c58499097e0cec19e86a70be203bc2c285ed0045001e54c80010036030c140827305422a7c17f84a30006012400383f1001e2a64001800d0002006c54f82810186014c17f81d1058a0b94040802c801f09fc19740079532000c0008a9f01860a0417f81d10a4e08f2002ca991a72012467c83f503661ba45e383e101861bc472a8263060e004c65681e312de21041068ba11506385457683d3008e134a001c003082e0004251800107be2a7a001c00100060bfc54f40039d4a0034000802f03322a64001801b1a72012467c800f197e0fd43788cad072632c43748bc71a1a22bc000800510d63ae472a887b10fa01540a78a9f1bb2009c0548489008a1aec5fb82950542184c0038bb107ca0fc423c81ac800f2a6406180490de22e541148613176e2ec40d64003953200040248cf9001e32fc1fa800d0006030c0a182810de20f6c752801b067e34e40098cad072632c43748129178e001c00680010036128c18384170022246c04f82c5195e193c22d8498800f3ae46138b950a0e078c0848bb705d2087454f8dd9000d001654c8001000a0f6c6f7804919f2003c65f83f5001a000c061814305023434752801500362a640028001001a004448d809f05062a7a00aceb900d234e4009833f195a309c5ca8507036608ac0f1853305d22edc54f8dd901521ba42478007800e0bf45fb80150abe38541328bef16da045c10685bf00c1004654c80010946105c0248025081e0f6c061828104e619a4174808704621b54191832700ce114418f8924800b001405380ad004e0a8c00780010006128c0088425018a034c0b38185023205ec088401195321a9c0138001153e0bfc0c5803715320004251800f00221a9c00280ad014e18bc01382a3153e0bfc001896b001a030c0b1818b0072023c04680870102133c37781850062258c20285870add00e654c80c305021aa201bc13b022a044c543403195321a9c0e781630502062c05783030ec207c4112401180021a0454f4005804e2a640c582a3001e1a9c0e381db0002128c1508295153e0bfc006800302c60124140802f0d8e097400284bf030a27940ef86ef18aa05ac17780810a12033c06586d503fe00440b782dd0f7209240b6843d069e0634048884905ee2b9c55682e7099a1c5c38685890815001654c86a70546000402482810d8e097438581810e2e25fc036800511d21e34174402f9532006c0d186ef1675009e54c8a9f00360034061828104e6246c2108a99001a006c061828104e6246c00082ff09460b1444484990976114401781e9004d00be54c81410a4e04fc29d865908f62b44144402795320a04354401195aa2a62007ca990186068414f801b0b71000654c8003000201a44ed400180022a7a003c2e5013e009a000c01b00022a64007800d061e004c03d8e151a7201242078dd90802000c67c8cbf07ea370c06181630502062c68686ef0842072c0408b6d0efe081404b83030daa0a541508e2b115e1ba40548ea5000e28dc35b8bc7093e0f844f08297090e02640498947007234340248cf9115e38546e18cbf07ea1ba45e383e113c20a5c715830f0802058c0c580990126251c01b82090f720e3a000ca991a72000c35b8e2b1bb2003c006830f000e00bc03d8e1501862a74200896b0092103c7528cf9197e0fd46e181630502062c6868001039e0e5c0578205012e0c0c13988af0dd202a414a82a1178e127c01883e113c20a5c2438947037200dc2b38b5712fe212435386bc80032a64001800f001a001c017804901860a04000809f12360b94102830301021b54187840102c6062c04c8093128e00e2000ca991a72003c0068007005e0c3c024840f01860a040c58bf907a222240218a99001e00341878003000e00bc03d8e150d6e38ac0248cf9197e0fd419f8cad072632dc054849f1d4a34344578dd91b861ba45e383e113c20a5c2438947012602644a9809d153a00cc20080c302c6062c00082c10082149c00885ed0bd604d402580590546216417386a106a21c32021c91b05ca2db40408079052a0a8436a85ed155a09243d04037995a385465f8dc3009233e43788d0d0f0e17ac6928c3b02a22fcc37f80fb15da) (ReplayFast.packedGroup 5 0x2bf43f6801b1a72119407e8201197e0fd46548bc7092e38540e581c9003e32b41c98cb7115e18f4365827d1d4a13ec2808b1f00122e844778487084a1bdc00e8021176e29040038eb900220b6422382bd013e3954291804f03a900365c58271005203ba005c0eb006a059a004cd0d009233e46568393196e22bc31e8dd912dd001e5508e1504fa2e8410640059532000c28480c302c60a040c58a9f05fe13ec28084a3000a073c0f6812118aa2d6c53a84bb10361aa2002c0051532006c061828104e60a8414a8001153e081400984a30092000c28084fb05fe34e457e8cf91a1a0c0c04b88af0c7a001c21281df018a29d4072881b155a0ff40144007953e0a5400184fb0a020a841a980010d021a9c75c85051542004c00e8021176e3a9417f801b1a72058c0c580071caa10044a3856f06a206ba003caa11a1a012467c800115fa1fb465f83f519522f1c2588cb91c2a376439b827d03f60a5c29140059532006c061828104e60a5400184fb0a022a7c15083530002081435385051542004c25182ff0a120bd40b1818b030603f421280d3014e29d40c288b510362ab40c0859107fa0d3401487f480072a640018dc3001a3a940038e15000a25ac000801d00422edc02486b71c562a7c6ec801b1a722bf4061814302c633e4140818b1a1a006472a8015197e0a7c0d084bd0402015c139806f028a005c1288c3b195a086c1a1800b072202a42428c1b01822c84613844b07ce002200ac0191caa0054686804919f2000457e87ed003634e40018dc308ca003475280071c2a00144b5801d00422edc0b486b71c562a7c6ec86f107ea32a45e38cb9093e2c840fd81d51d72013c6278473082e32b4229844f0726129c1698cb10ae603ec0158bf30db230ea00cca99002a000c6e1800d1d4a001c70a800512d6012400081690d6e38ac54f8dd9003634e457e814319f21bc4686833f160a0c3c6568cbf07260fd46588277115e02a45e3863d093e037c00c84871d72075425b8473082e113c11d82d30ae600ac36c8c3b17e6093c71983450482309a00ac0031b86001c70a800d0d6e38ac0008a9f1bb2006c69c804915fa0bd467c86f11a1a008c19f8b05195a32fc1c98cb104ee22bc5e3863d01be25bc5fd80151c65008e54c80031b86003475280071c2a00144b58dd9153e006c69c804900022bf4061816319f20a040c58d0d1caa148c14b8023053e068425e820100ae09cc0378145002e094461d8cad0436002c1c8848518360bea011cdd9153e006c69c804900022bf467c8d0d197e0fd46548bc707c2278445789ac8033000400e8021176e376454f801b1a72012457e82f519f2))) (q (q (ReplayFast.packedGroup 4 0x32b41c98cb7115e18f46ec896e800f2a6400d8d390092000457e8d0d19f2072c0c58163000614240e780fd0392007c1008cad072632dc457863d000a370c3f68465197e0fd46548bc7092e0bd4752850515423854365827d0012001c202840111c2395414b86d11642148c03181d4800f2a640b180030a12062c0e78121084a072c0e486f714ea140427d80d301fa0804353801b01860a0400386c710ca22d401e827101d6206c00780ee800f2a64024800115fa006c69c80051b86062c0b180030a12073c07e82010396072400f8009024214145508d0d19f21fb42328cbf07ea32a45e384971c2a32b41c98cb7115e18f4365827d084a1bdc53a850109f600740108bb71d4a1a9c0f28a9d0186002c61d81510dfe01340038a99000601240b185090316073c0908505154200146e18d0d19f2000457e87ed003634e423280fd040232fc1fa8ca9178e125c70a81cb0392007c6568393196e22bc31e86cb04fa00740108bb71d4a1bdc212803d0976290424c8447041a3ae44df8e2b013e1adc72a8210800f206c003829500fe04c438b80590e1226c475c820c800f2a640b180030a12062c0e78121084a072c0e486f714ea140427d80fd04021a9c06182811036003454c80030092058c284818b039e04842828aa1000a370c6868cf90002) (ReplayFast.packedGroup 3 0x58c0c58a9f1bb200cc0b3802b0241003654c80030a12001454e80091caa012400082630016140400d80c30502001c1398295054213ec58f8aa1053e025c6568cbf1b8634e457e816319f2062c68680fd015a029c006885b1876054437f803e801b062c0b180030a1203f405381670305002e282800280132a640618281000e003400d8273053e002c55080051b8634340248cf900022bf43f68d3908ca040c6548bc7092e38543788cbf195a0e4c65888af0c7a1b2c13e800905420a540018ea509f614045908b1f174223bc291804f03a9003654c801b0186001c3bf400b8a0a000a003c007153d0026686804919f2)) (q (ReplayFast.packedGroup 1 0x417a800b0036001c5508b4f0d8e02740b1818b02c21bb2001c00d000600140048e550016006c0618281000e09cc5508dc3053e2d3c0d38a9d0a12) (ReplayFast.packedGroup 0 0x11532006c3c540019532000c54c80091caa00344a38005153a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088040000080a0001000000004000820004000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088040000080a0001000000004000820004000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088040000080a0001000000004000820004000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 86, 101, 107, 122, 156, 173, 175, 183, 206, 215, 219, 228, 231, 234] 0x490088040000080a0001000000004000820004000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
