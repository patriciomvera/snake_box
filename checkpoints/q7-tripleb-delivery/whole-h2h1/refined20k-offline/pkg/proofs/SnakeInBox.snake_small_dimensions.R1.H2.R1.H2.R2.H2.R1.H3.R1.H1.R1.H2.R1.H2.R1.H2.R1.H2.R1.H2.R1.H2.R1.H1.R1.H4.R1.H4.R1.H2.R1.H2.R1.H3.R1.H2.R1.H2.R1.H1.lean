import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214426811) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x85)) (.fork (leaf 0x1ba2844e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x14624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d18f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xb215429815) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6565234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1141f5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2844f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45a899)) (.fork (leaf 0x10c153) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 40 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0x12781e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11518f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429815) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b43584b) (leaf 0x131832))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee19c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x104177) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a899)) (.fork (leaf 0xe615429813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x87)) (.fork (leaf 0x1422744681d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb355f2bc)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba15429815) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842f85d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11b806)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac6586b)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb215429845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x111197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa1742a815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b839)) (.fork (leaf 0xe615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18624c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1aa1642a853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac728e3)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722d44c839)) (.fork (leaf 0xba1642a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b85f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19224444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16629451883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1941a825)) (.fork (leaf 0x1822844e891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x10a177) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xee1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10d1c7)) (.fork (leaf 0xe619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c678c7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722d454839)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10e1a1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1c5)) (.fork (leaf 0xce19431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11318f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742a853) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c440871)) (.fork (leaf 0x1111a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622b45588d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x104a07) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea1642a853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45689d)) (.fork (leaf 0xc21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43b859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x996181826485833c0478189d913b6041a15ecacf12a207a209cc139158d0aee7228e5682273ae40898eba856f3d5c15b42b99696166a08bc1171ec10ade08b8f5e855f27144e18ade8557257c56742a994f629cc56f425d88ca0972153c8250db10a4656488250eda0a4214aca7b108a2aba148cac90f12038c3c3428f8d821c1a141c55107b1097e49f826b04be1b5a12ecad30b9e097213ecf0109ee3c0a13dcf4b0b823d3213ac91715bd045e7ad81171eb909ce3e387c50205098e467826284e32b1c363870684db1f0c3e0810284d7209436b42678eda281a132c2310595098e466810283ef07dc565425f9072089416640d981b2041a12ecad3043e097211fc825047d09762d7859a849323543e18680848f234c081423d959220943b6823c8483165c569423f927e1b5a11ecac90c8e286c3c3423786ea0dc40804233895612cc03d84f3020903ae47b80eb11f9085e5668a830fc1085608687b70e761cca103cacd02b20a020fcc10d0e761da439941eb959e21cc47b41e991fe2dfc47e41e783e22b2a0f2c97f1302040a0f1ca7f15a507864a3894f15bd077e483890b020d077653f8ace83ab2b341408b2104f9073e20284030201072645a892a838f0f7c1f28104838b3df47c6416782ce36ea0dec1671b7106ee0b38db68373059c6da41b782ce36ca08ec11d199506d608e8cc8835f047466341ad823a33120d5c11d198504c60988cbc835304c465d41a7826232e20d2c131196d06860988cb4826f04dc64f4197826e32720c8c1371935063609b8c98831304dc64b41818016323a09ac135187d05fe09a8c3c82fb04d461d417b826a30e2093c127183d04b60968c0e82f304b4606412f825e3002091c12f17fd047e5f8811f02462f8a0bbc11f17bd05d6562865e82e72b1432e4171958a196a0b7cac10c9905b65c2892a82d7373c6e8816990ee2b3a0b3cdaf000236c20abc1ed159505564c189850205050e0e3878e807f0ea401f83b0827f2b243c68b5f0f1504ee60b8095183104e63538ace826f324c0868c94826332c4659812b9596059c56687528253328458c8ca2824b3334667812183422b2a08eccbf0222330208dcc7f18fa2c4462a400b801631e4634400b826e04e409a8c41026630cc0988c23025a3054095811d02420494094811b00163e2c7c48ba48017002c5d9411b82362f02094c129179504960928bd8824304845f4411d823a2fe2095c12b180d04e66218c52826f04d4099812718ca319c62a8c43189e30fc6188c1f182e2c0c60c411f823e2f340848bce823f047c5e84135986a043c61b4133824e04c46104127826604d40938123023e2fcc5fa8bed17c22f8c5ee8bd101822f3a09ac12f180504ce0968c10826304c4097812b180904c60968c12825f2fec0018bfc825b30240858c0a825704740938bf6823b048408e8be6824304940908bd6824b04a40928bc8825304a40958f891f0e2e8a095c00b176104a608d8bbe824f04740918be4823b048408e8bd4824304940908bc6824b04940938f871f0a2e82093c00b175d049608d8bbc8247047408f8bd2823b048408e8bc4824304840918f851f062e7a091c00b1759048608d8bba823f04745e1811f02423e047bf8b9a8243002c5d4411f82362eda08ec11d023e3e0c7c08b9c823f002c5d5411d9772046e5618bb480172afc5d3400980122d74005411980122d6c005411780122d64005411580122d5c005411380122d34005400780122cec0054005800a2bbc0034111800a2bb4003410f800a2bac0034003800a2ba4003400180022b9c001410d80022b94001410b80022b8c001410980022b840014107958a2b0456d410595862afc56c410395822b1456b4101957e2b0c56a40ff955a002a07ecaab001503ee552800a81f32a6c00540f79532002a07aca97001503ce51d800a81e328e400540ef92c6002a076c885000d03ae43f800681d3215400540e790a6002a072c761000d038e3af800681c31d6c00340df8eb2001a06ec72b0005036e394800281b31ae400340d78d66001a06ac67d0005034e33a800681a319cc00340cd8cde001a065c66d000d03263358006818718d400140c18c62000a05fc0070c5e001205dc0070c5a001205cc0070c52001205bc0070c4e001205ac0030c4a0002059c0030c460002058c0030c420002057c0030c3a0002056c0030c360002055c607001102a62fd8008814f179c00440a58ac60022051c45b0011028622b8008813f1154004409d86da001204dc36b0009025e1b48004811f0d94002408786be0012042c32f0001020e0c0800480ff05fc002407d82fa001203dc17b000901e60bc800480ef05dc002407582ea0012038c173000901be0b8800480db05bc002406b826a0002034c0bb0009019e05c800480cb02dc0024063816a0012030c0b30009017e058800480b702bc0024057815a001202ac0a90009014603f8000809f01f4000404980f60002023c0790001011603b8000808701c4002403f80d6001201bc069000900ae0318004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7c678a81f0837b3aa40de41bb9d4e06ea089cea502260bd4759411382263b02224ce5f0883392421fce3b0857389420ece0f083305ac6fd41af9b9606ba1b2cdcd035d06b66e481ac834f371c0d343639b8606920b5c1b706c60d946e0816b1ba50d961b28de086c70d8c6f741679b1e059a20bcd9102cd06366c6818c86fb362c0c6417b9b1205ea1b3cd8502f106de20a81b706ce360c1be8d9686cf0d9c6d244159ada104e6ac840f9a86102e69684099a3a0da668381ab99e606860928cde8313320c09d412586c204940d581a1194a32040c44125824a33421b0cc6d038b311462b412397ba048a0bfcbdb024504d60e2813502fe3dca09ac1351ef507160e2836102fe3dc21b0c1351ef10b0e1618f3306c23ca2161c2c31e790aae1558f3106c23c9a155c2c31e7507c60f88f2f06c23c920f8c2c31e7106f60de82f51d6d06f60898ec4837706ec17a8eb48377044c76141b983720bd475841b982263afa0d7c1af037205ac6ed41b986ca37a20d7c3631bed06b60d681af02d637620d7c3651bcd06b61b18df4834f069c0d6816b1bad06b61b28de4834f0d8c6f941a5834a069c0b58dd4834f0d946f141a586c637c20b3c167034a0df46cf41a586ce36b20c6c1bd031a0df46ce418d86ce36aa0bdc1bb02f60df46cd417b86ce36a20bcc1b902f20df46cc417986ce369a0bbc177035e04bc65481a682ef049466a413b827606b40d2818d194d04ee0928cd2824705ec0f8813b02f2048c0bb8368854f3a6c2238e9c83370aac5634035806200cc01a82a6827b04340cd815f0279101e16f814f04ad100652e8a61068e12ca192c10d08d2051409e423b94ba08ea190c28702920c94190432986522b4a188cacd02b20c420b0c10d0332058409e429582161a02147c28f158d092608582488013002414a43ff8252212a1fec6d916ca1b7a166c2cd164e0b421fdcad30b3a2cd42cb40eb81d62b3a05ec10f01790fe62cd8ad287ef164c56943f58b3a2b4a1f9c7e915990fc63f28acc87df1f9c56643ed8f1e2b2208ac1151479046608c860087d323e4567433392022b3a000c00106650f56086813c8103042c040402d821200b20f9c1f315950dbe002836e830704440c143d1822a15a20f7c1ef159507660ec8ac883a7074c5644073800601ca0ebc1d715910f3e086873284f309e45664323800e0c8a13fc27f15990f363c28ac887971e3456443c98f0e2b221e3c119154d0f1647e8ace878723dc56743c194922b4a1dfc009155d0ef65218ad2876f292c56943b5948e2b4a1d2ca4515a50e862ca8ad2873f1c1c56341e983d22b3a1cec10b0d010e6e3818ac683231c24563417d8e0a2b1a097c19102fa321c08d8c7d18fe32243898c6b18de3164621812e82fb05f41cd817d188604bc62d8c4502f607c409d817902460da40bb8bdb15ea2f721cdcc5518b2310c09743999ce20bc473941d183a22b220b6c93b02d90a9e1538ac8872f2e044954393959605640fd81f6872311c4080438f940e2e0a1b4c36917dd09ee13d8f50871b09ec7a7417d82fa31d209dc13b183507c60f88c288717288c503438984aa2c6c12c43879e5628ac7964083829a020c12b43839c420f9c71143819aaa1fdc6ab437f9ce22434739437d9b2a04a46c9437b9ac635946aa8d571a922cdc6a043798fc22b321bbc3b115e60eb21b6c34708410dae50b835483eb07d4565430994b2294c56f423b94c20d1c2554239868e16fc2554217868e16b42554181832a0b7c1694137959a1a9410b41338aa2062c29641318ed21dbc081412986122b344248ac6824f08ec11c8100823b1dc43b98102801704a41b5811d026204b465781370016310c0938c4b0302046c62e400b8302046c0998c6118ee002c648436b824a3362094cced19d60dac66d812919b90dae0968cab035206d40cbc12519ad04b60cb836b02fa31dc096813318c50dae646817d18e631a20bec12d18be310c097c11f188d04b608f81271899047e0be836b06da04b40978369023d0db609d8c1c86d707c4615436995962fb402e8bea86cf36840038da286cb37740028dde86c737ac45142f59d5a0bd475543619e421504791417f9eda04647b741359eea00247bb4133824e314409a81f1026630ba093c17f06c204ec093436183e230b21afc2890122095213bc27715990d760ad81fb03e90a966aa82a51aad0d6e569826d048e290a0f8cc250272309a0f6cc7d18fe1c7c38c810680df2b2c0f6806f03e10d66087810486af190c3c74355940e2e1a1a9cf010a0a3c0a19ec12b02721f7c13b433988020fdc0824337959a0574188433595a6290c5c68a4885030a0456643318b322b4a197cad314fe25dc521432d8f122b22195c70d020d0c9e1d8803f096612ac04d83268653296c4b38a4a864f01ec0824325960a095a190c2870292096218fc4f309ea0412062c0c5018e040218ec4830902040218dc3dd05562b1a18cc1c707550c5e02c83d886270b3416b8b3910310c46143827e861f0a24082430b943628741a383a8860b3c044e58f028603094c57f825685fb1e6c3d08ade848f235412342f592a62b3a179c8c7159d0bc648d8915020d0bbe2df842085db2c740f942eb91f62b3a173c97b12f2040a172cd091a3d0b766aa828d1aad0b3e5678a7f119a21cc4808b6911f50b0e79a81151e6d)) (q (ReplayFast.packedGroup 6 0x1d1c50b83c8890714cc11c431d9592053c019819303a10916569848d0906091418e448d95a616c41fc83f50452073a122c1cf09ad090e1228243095507ce2d8842082b72b2c0ad81fb03e50e1e1c3850685eb0e1c17a42a7854e12320dcc58f054e06e20f8c38703e1044e1538112889f05fc227436386920d8a0d3c349034d102e0bf8123081635d20d6c3490359117e1a4845e82ef05fc0bb412f82fe04ba092c12302fe0492096c17f025905ae091834902fe05ac730441d82fe048c20e440982fe048c20441b7824605fc0db440f82fe048c20745d7824605fc2058d6e835705fc09181aa834305fc09181a0831305fc0918188823705fc091811a86d305fc09183691a951156005845489730e1c25c427b870e09ea226c38708990aae1c382aa8933163c24c44978b1e125a0ddc2a7037506f61538e99037917562c78ed08ba3163c769403783a200dc0eb45c98332067408045c1820a0c7c1a184ac8b7b2b2429f81d1007a010436b45bb85ba358a2dcc80b100e041a2dbcac907da2db4196458b806213a220bcd550546355a1b2c3e500720eba0c6c349054e163c1c38acd1a820b7420c8d5f085635e40c68417035a0d9470284791c320aec717847f1c86123472984971cd2126c73f84b91d26045c0dd858b1da60adc771844b1df23c2c15545b3812616fc20f45ab98fe1c4c63e45a7833e168e18182d28b3b048c0bf8cf10355166e1f083e315b916660e3834d07b9165e565830302ca07d22a7c5bf0a9d16561c18e2e8b27340c29d879b159116061c38efb0aa612dc22682ab08a7045c22582b70b15002e0bf84530b2633bc2c885810015164e0bb800a8b2314ec66d458f9d8e25f4764417f9942054465141238b1e048c324817e8b1f2b240bf80410245162e7b581348b0304bc096457f8d3e0e72026c04d005e00b226cc1fb09b115f65408977149915ee08182e70ea207e22bbc96d149915d6564810302621cec0684573873e032c1cd457196c61b622b7c70f0e222b7a2b5cac70e161a641cf404b805e012c01642958d3e0a522b4c33f0ac9159e56580591596155c0b2819d02ad15961a780008ac700cc0164561813a10ec082455d8b42167a2adc07f02090f2e18183ca8ab32b3c54185558d4a0f0a2a9cf0b1e1a09f47758ef48a9f024c29242119a060844682454d9aaa1ffc6ab413b99e2069208fc53d0b72046208dc11f023604ea2a5ce2b0a8f380470a45459a061e5c682453b9a06080c68245359dbe3bd2298c86f020d14be0cb81b48a5734ac6994525829e0942290c5af0b3d147e09883d08a3b35544008d5681c30fbc0708378845f08b411781008447088411181008a37391c72740d78666035c1e143d18e6a0f3a107c20f07a114667348e7e869336f41a48dbe8797067c165435186a20002068c3c901a20f2a28aca1114322b7a289cef91e15142e21a81048a0f12e415581170896065c15b81b48a0b0c3456e45039a66352206ccacf158e1a941e280eb01b20e7a280c689073913fe1658b2505a113f6563870b0d360e7a27dcad3044a13e62d883a089ef1a841ce44f38e161a3c36d43f38e9e0fca1c8c5ad0721074e56481d3162e0762278c30305ad13ae3b58767020513a61d58b3f075d139e40f84e58eda2062271c9c71392041a237c57307210bb656582ed03cd0e462e083a4862b11bc1c842ff85fe0c5456e44e1829e14fc1a38239169e12a226ec33b000113660a581d689af2b4c2d8822b066113562d8808b0841134e40c823110822b32268c033098d133e19f8000899b057c1ea44cb83f607fc08244c981261082263c3470a7e0ea21b5c76d06d5131676d8ef083733b3475081b8898739dc74544c19c96399a25ece4b1cc111267138e3c888337f470843679bfa385a1b1c36706c510fe6ad8d6e8857356c6ba441d86d2351220ccd2f1a8910566978d4a835706ac68f4125824a33ea209cce119f506de0928cf4834b338467a417982f2112473c417982d61104731416b82d610fc726416b82d610ac71f416b82d61074714416b82d61064709416b82d605e40d281b71b8905ae0b58dfe82f3103c0bc84151b0d103e20584131ae1102e204840f1ab910261b4840b1a8d0da61b484091a610da60d583691a4106ae0d081ab1a15068609281a119ed04960c4812519c51146467868902161ee4350868086c328d433342c39546198a0e2caa10f49047e08f84508277047c637813b06c232120c4c11f03120714638427b858609ea17ac2f504f51136161844c89730bd422644b79dfe3c42251cefd1e21127e77f8f0e89373bf478744999daa3ba224bced51dcd123674b81bc891339bc74244879cda3a12240ce6f1d0511fe7368e8288fb391472c44799c3a38ca235ce1f1c65118670f8e3488bf06bc704436586ca38220b3cd7b02cd11766be8166882f35f420b445b9aa6359a22ccd511acd115e6a98d6888ab349c69d400b8016345a229c00b1a2911466378188823f114408f8c4888a3311462d41359eca04d20dacf63026906a67b28f68832f3d8c7b4412d825a33fa0bbc12d19f9002e096800b1a0104be0bb8ce4825b11440cb81b5035204bc0968cac88a305dc674444f82ee339a09acf670269045e7ac811684f73d2413d444d9e8e09ea1c6cf450719112e7a1838c85873c7c16142f59e3a0b0a155cf190555) (ReplayFast.packedGroup 6 0x46a172c6c905c90da63648c4306d11156364845480171b240058d271a79045e36a8116856f1b5415b47178da6390238ac6c91a491c263648d228e0f1b4c721409b876200fc04d830e8e0b053c2d784b487eb2b4c1fa8b3307411c0e22383a88e0305141ea46ff829e16bc25544538daa113422946fd85ba34fa37ccac90292076403e8256800f001c56e46f79ac234ac20c46f38d92310c0db82e50b2206aa14dc29b15b910ae215817a8c8b2b4c52e8644874f2d141d346f1828e1a1a376c8410f4e139a375c53f074d1b8e0a786868c2f185c70646d5959e3d4c5478f548da738dc30a8e3886f7353c1bd43b595a625dc1e043918b5a2b4c2e1839117320ed2368c6db16c21b7a151c2a3053e0412367c14509991b2668c82271a3516ee5668d411a9a16ea357cad30d5e0fda259c4b3163612ba363c30f07111b1601d83e507550c6601d83188d7f0d1c316802507511af62fa8ef88d7701041d44259864209622fcc43f06c500e608280390bf119261a386ba808319240208ac88d7716b425946b9868e0ec212cc30f020a024412c42939aaa0a4c6ab46b7959e0bac5c783e8827b051c09e46b598862b1c63485ab03411ace18782808313310c0c446819a6a352434046b18caa3862357cb5306611ab63d787b102050a660e382990b351aae0a682528313062408d85ab18d51aa63b883ce8d4f26ec5bf89bc8d471b7436d858700820bdc0e843399c420ce4711469f82f6357c6b94325828a12aa031c42100c610a20b1c163064905ee338817a86c719c41b1437d8ce20df222ec67108b9059e33881668d3b16b423284b28d33293c2b745a98b860eda08cc5a90231179e46385e6809f011c02782768d2f059427644f185be13c234ac14f05be088c04582508d232b4c46383bc8d1b208440c468b829a13d4258452b9ac60dec1c0852a8d0f16fc12846858a8226244be84aa8d07340c3cf8d048d030b746af44c59e0e3c241828ed70989178e7808f0313b6178a33fc005020d19f6143825680f701ec2594283838e0a0a142c28b050a2b7233dc7b70f72040a33cc6090106041233bc751079d15f63d6857c8a23157c2888a068ceb2b4c33283bc8ce7170c2d683c08ce3360417b8d7e825b04b46788cf88bc73c042f18f028cdf1a942b9466d9592207c24644f995a6073c27c4627840207f456e40bd820a0c3c048805f80be019431380bc824f049c31683d48cd72a241df44f1843213c21f7c12906060fba272c84109c919a608e88411031197e56486430cbd09d648782748ccf095c304807d038d19964688ace8cc72b3c0ef810710de0cca32fc0cd0b6d19766aa829f1aad109e2138b050851196e4a88ace8cb3227c450826c88b7022c1b6445788b6115c6aa8d571a9a350459b8d3e8ba318b42d683fa8933089416b4497828e0582040c08115a50a9e1538498837b06f424c41a7837a125a0bdc17b034d05de0bb8d10825b04b468944998ba212620d7c5d11dc906b60d68349035e382a32bc1ad1c0d19560d68e0483773a540dd41438c92050a2afc55f15950bde17b8839159117663da876d103e134a2b4cad3044e1762264c5bf0991136626c8ac888cf119c2b4457b8a6614fc2a08ac90eda0d522b2c0b50af511ee23d85648ca7232427b45e38a1e178a08fc443023d19463d7873b0ece0f3a2c9c5931a09104e227841284931a8c124464d927624aa325c8a1113e040a323ca7f076d02960528adc8c8b1ecc1d246419d2606ea31fc97d12ee0e8231ec19d0c770164016463995a622840aa83bc899f133c08046378c8e19241d44635959218f424646338e7e0f3a318c97715a5057e566830302be0a02040c3a1010218b2317c2e104a918b62398475020118ae1068adc8af702c405787a90af5072649d81c88c530a9c24b405d80ba2b2a313c05500ae0952312c8a1113e18722eace7b0227175474781128c47340c17e8d048c43340c1098d04881b103430a892b158e2544567406580c601a412a405f80be019412a45878db62d7c36e456d8eda209430e8818885f210440c440d8122111c2b685eb0bde24fc2c382d90c3e10bc21b840d15ba14e4451859b0761161e2c3856d01220954034861f888e24ec1a3841e8c3b1ef43dd81028c3739c421d8e728c3316ac56346179c422d2471144c3898606e230ac8cb159d152656e85490402079a309c89f023918461828ef51dae3b7a0eccac903b22bdc0eb460f8206227a306cc43023631a22ffc6890f5617fa0c9c18f03260402305c09702091826128806104ad181e5668d3f070218166a48d5e8c073c2c155435d86ba2b2a0edc1ff03b50c3e143830e81c32b342b980e101b1180646288c9020517fe46486a307391596201833b06e215921bdcd6506f634fc6a442cb85a62c3416545fd92ce138c4de45fb918e25441cb432994fe0ca22a6c54d0a3a041a2dccd550b72355a1d5c3ad167a0eaa2edc1e50bb517e6299831886db111c49d836c8bc7143408289d90bc517de223892a8beb174477145e9967a10922f3ca8314990de6420837886330dcc18c45e5828e09422f1c003020d178601c84450b1d177e450889f04e508fe323823e8bbb259c2edca7f1499052e0a584f50969176654083bc86571c2c195458f868e14cc1d4417d958e05f45b381908a0f094403c825489af0d041d8448d9592))) (q (q (ReplayFast.packedGroup 6 0x340c6828acb0422082211ec15104791a4656988c7065d10265698a7f0d210bb60ff805305d90b9656985f309f505ee0c4844f19f21d140d282e50aee34ac204817b0dfa10aa27ac5cf048112b60a684f509591e96180805e8eb301d4036875880f701ec255479f83ca19da276c34d09d91e7653f8ace854304a4150479b80b204023ccc2bb08fd136e77584da8ae70f8c1bb429787be0f9414b40d98ae60362282c62703e90fae18783eb05090bee2a28683020d0a7617d8504852f0a7414b431b82d20c6a134c6a51599017e187805f0209086e130826904ad04f610d813c8f230c8c56e4663904a2062104c20902090f5e2a286830cc50ca602983d682a7081456e414195a622e419440138282054c009478f92a20e5a150c12b02ad0a76150829d020916de09d83fd8b221d12069c64307fa034c2db405f811a017a3c6c6a107851e2e02e839a8e9b05a443a83d8850705a414146978b9e1a5a302cd330c0a1c92099c537026504ee209813b0e110c06143830087a31d341e84301829a0c021bccd5f06f90b0e5668a8d06f105d616181748f13019408247879c5e11f23c2cc55158e31a439085ab0bf20e04152478395920b7c0a781d68b6b0dd42da47538d4a0f1209ace0d07061d4a08bc11702691e061e28b7b05d51dfe41088188efb39ec0dd477b8cae38620dace7d0375065e0cb81b48ad72b1c4a8856a8e932d541d047078236069234ace2f0e29193e72d84bc8b47061c2d145c58b62024c12a45a58b8a16922f3c7a70d190b4e0c382d28baf3b8477a8f0d055609ec08b81350e5e07c413e8f068aef34ac69984150e9113967358e7e856f3c1c15b42a59a5610242fc86fd0bad0a664a8892a852f0a6414b859a853735546ab82a505350a565418576824f19642f34013802e004c09340b3816602b414a4015802a003434a4497904a1392234c97b0f5e193a22ec4690442125a0d6c45d0359059e0b381ac88bf117422f41a982ce117a08bc1170351065e08b819688fb1c1c23e47518e0e395238ac7071ca505de0bb8714825b04b438a437d9af20df2384cd0f0e1110fe21f8ad28ba3174456944d3844e134a354c951158d11be4be846e846b11d411a460792d61aa2288c5410a21050e0a8814282e701740b9417180ba05c21c6c38d0c0d1a063408606887f16c40e783fa86c710fc1b143798ea20de2225c44b1e050de656686a506f100061a5800089e3061c27845d78bae0d8a38cc7191e0109fe2e3862680af09dc02b827e8ef3357c215438d871a1a02205ce5b1cc905ee205817a8eef2544495477589c626fa353c5af0c5a0e821b0c361109d0cf619e89028ad72b1c3528a8d0ad60e7c2b984e30d4e26fc3a7886f06551dae19085b101790b4e16f822505a514962d785248a27126c28946ff8c5a1bfa3b3c2e508291c0e05d8702887f107416e843e8ecb25444954349855607c41a447639146028a3b0c2ab056d1c5e17b81d28d9f38b438b438d8ec2357a15bc27b03e2045c1c681a9056e04d20c2c1850d9d1d861c08d408eb72594503450d8eb60d8a1accf011e060b04287850d06b11d7e01d86ea87730ee438e4235830a08d22dac0330759160608981af096f3be42c084b71dbe3b5c18285b48ebb06bc77c46d780821b5a0bac05d02e91d6e399843e8d531ea43544759895e2d4c25447579bf238341c184488eab2b2c678853b081108ae66e8ac9159633c429d822a8ea738543a147498c0e0b746af47059aee0df2305c465063e1c12021c0430c151d166868708831f063c0b144d787be135a3a1ce2b0e2d1cde6af8736845706941724229845208ac0804741850a096a39cce4f1cc90dbe1ef836e8e6f38546b9817b1c0109e659782788e331c64781425384a62c5412a473585ca34d2399c2e508311cc60f8872f871a0ada396ce031c291cae71587171c9d1ca61548a4c8e4f2b2416f818703b1153615180050a991c7e18e862c8c0f34d4303431d95920b7c18e46f78bea3d0438f46079a7e181c6a486f68e4b35cc0bd472380760f941d6472198aa2b1c63485ab08391c7e77c85b59e160aac229428b843216d414584068a97152c38b471d87622bdc1d7440f881e0d8a38dc49b0bea144e28983868e33143428781048d531d44319464f8e6e1d343544235846a1b3a161c2c30c9d15f652f857c8b4b16941fc444988821122381c0b7159e077c34d82bc8df3218c4d0429584da0a5236ac12b050115a611282190ad22b321eac14707a91b4e0a883c889cb1efc27246c9819e0ea216cc2fb05b20b4a06fcac913921d0c35380df027d152e7068df90706152a338c2190b4d0d2613d838d06910efe4ae83be8c9b0bdc41286f8854735541518d568b43043c083415d82ba060a2aec6d10e061b6a297c5c70ab9131616d82f905a5112e4e889d715bd0d2608b82b70a5d06e67758ef50989029622582b681470ea41d680a3014905fe56985a10b8e0fe20bcc8b512a21932091c6d318861b2433881b90692048c0bf81791d15063636986d50319160636a85808b3b1b24621859c870f1b541c344498da61122205cc430d92102a23ec6d308f90aee36982ba824b310c092416b8da6310c364867102d5107662186c90839102662186c9081106de62181b6881f310c364840e8baf310c36485d68357310c36481aa8343310c0d0411b9886) (ReplayFast.packedGroup 6 0x4ac56685fd13ce0b52121c9ed0d1a1bbc1218051008a10842fb88c7159d090e08084d10bee231c56740018dc616fc0a78095008a101c1218001068e0ee440787bf096a285c2de8acd088e026a000c977076a1b8c048814f0b7e150419f8161000212ac25a8a1501061b1408243b58b7e101c3718091012a053c2a086c5068e0ee425a8a171332020c18e83b5149a071c08281010cca1c740028701088e0cac29085bd101a0fca121c0910b7e150450d8a1509620d1412142f38996079a0b0c4030ce9051656583db0de625dc3d98673057e223c2338145068e0ad441087b302c20144022865b08420bcc2fb41618202159c2688acd088e140416a4145828a0582233c46708f619d227bcacb03fe1d2a1edca7f159d0a462df814f01220e3412d4247829e16fc1a387270cce1c72099c291058a0afc1588977068e14fc0998773102e20443b687710dfa0f6c3b98771048e1404360861309ee2b3a1edc6e3029e1e0c04a86670f7a16f2099c2c9052200244bb83db02662b2a1edc38b1142227c13983b907b6177456745018ee61dc4123892b0dce140430943919282248c394429185221f1c3e2864a85230a443618ac9104a1db440c86ef1256231c5674291959220943b68819111e125c37786e5108a2b2c56687110e1e1bcc16282bf05620a441e4832b02a2001426688a107220d1c3e5866501d62b3c53f439190162b2c1a382c5057e0ad415880510cca040449585f700b200944a086c10b1e0ebc1ce87fd12ee0e442af8a230e52199c0f3480b9016231c567480b82a20d1c49585f707221b0444f8421073a011408181010e76009412b83af07ca0c3a3e5c351159e29fc3e548098d12194a33bc2e70ced201e265878287e72b343ff83f283b700ec0ed480595a625dc32346f38de622d456746f3958e24ec14c8ace81cb33c45658c550b561bca071c0e301ca1f3a401c151042d20061a3875e88a73be424f84528b730d041d74229828e005c11485af0c11137e77584de87031e7c53f86ae85270e042dc8acd00060a4c082463b95a61e7c54683f904622b32063c0c7006218ea0facacb03ea2bf40fb41eb959e1a9454681ea8ffb227c45087fb82620b9c50345a195a6173456985ef04620fe2217c5450b42082216ac7bf085d0486090876d15960c0c16a47818f022b3a3fcc3990006142a3fbc09306351fd60aa8ad28fe70d1421a841e8faf2b4c2d6846509e916662cc81048737172413243879c9e39ac244862909361f5c1c34269958e04a41818269073509e62af82a084ef09e413b47ef94fe191c5ba83bc8c9f044c3278e7c8e930864180433195a61d2419847e7959213ac1e4449985be126204ec08f013a12a23dccac7108a20f439447ab80821b7a37ec5c30b5a1bf2025c04b0201098e5698263065d12b63458b3f09591e7e5478ace8a3b0b7428e8acc8d7716bc11284068d4f0dcc35d46698fa61f9a0bbc1771a0604b40978cdd19b62cb4682416f808205ba19dc3710675034e0698ac88a3f1efc33443698162147a0d5c1ab06d118ee008863a815f02bc3cf464d904219322f3c1ab0f71175e3538ad2852b231c14a45a5904a1fba176c2ed159515fe3d58aca8027003c009413386e604ca1fbc5a515a506e62eb81b8878321042f342b995a60ae41fb43a595a60f045c883a488e323542bf413d88e204f2285c50b1ce1131611884c48c8f191c569401d803a006410445978046007c104455b9596061c2cb400992ae289c00444b18962156c0eb472986121ca233cc14f05be15a433c43b9829e1fca19dc33b077213723f9c53f047114862d7852105be086a3f8c533007d06ee0dd8e7b1cfa0dfc72384bc8d33259c3234555829a095a1ffcacf151a1552088c11107310f6e52a869886c3157c503433387b62bf41ee41dd83ba0cca177c34705dd0876045821d04a105c61ff836102e11fbe17b86708fdb02fc3f44183850e07ec0c1450b9ce6186c28547eb84120a923f4cac70656041c34d81908fcf0b7c36280bc8ab700dc2ad44c9868e13223f2c33b08411d2e02981e68a3f1d2c28f47e383fa083409f46d385ee1b4a3f0c21f050a095a015c1f50056055a0f7cb2303dd1f7e09581568fbb018c02184288d671acc56646b98a661ae23edc1c7052e094e04882528fb339ac2448629093612e408b80a505561f5e7858ef90bea19043eac40b1d011f4e10c82df06411f4610c8199028e13323e6c76d15911f2e46383c2863708942d8850685d70f1418d82ea8f93244448c8ade8ebf0f943af457f8f8615fa3dec447127e0ec20b5c16b0986048c3ddc37f1c8d08ce082834304651ee61b48724847f0254049823e8f6b39f4089434b869604020f5c95103d51d4e048875304a50c6629b801900360c62030c0610ea51eae0fd815903e91b5e21083a9012a1b5a3d4c063064d1d8652e85dd918e17720c5cacb0316154417641b99dd63b8477a81b91e1a1d8227ac4f515a5160638a8e691cfe11fc32081bd1c9e399473d85808f4f040411b863b8b9218ea282cacb030e14122f4c5e908451d4e03485e9071916de2278acb19e233e42db452b9a6616ec6a7852a80ab015402d8422871b01a4030842282bb0414187815c86d306242278cf90e8a34d41b4838d02f5114e78582ab08a5112e2258f008dfb2b4c12383a484232b3c4a887528413)) (q (ReplayFast.packedGroup 6 0x17d476b84950c661cfc079825b02560a140fa8213040204fa0a1c9b904f226fa084c287040d03ce24a8a171592189c0ec4051868e2d4c35f8051008a108204dc3471bf2391c569846d08ca3bac7898b531e8225f4695817f0a561db4412808508be2264072883d10822114706820b159a35041c1837d05ba106423c86551cb610ac15d8e191c02165409a87151c9e16047388e730c36246c48c89110bc614543ec838b1dae228c56f849103a2250420d84110dad00a6000816115a611cc23a860d089e04b400580c518aa31a456385ab0b6e34e422b846d159e05e44a8888f068e0ac4164811f1bf2391c74384651dd63c4c5a98f41057e204c40b880f09fa226470683830436185446488c50d5e0e040148447087a228c45081b30c961ab430e80dd1a5605fc0e98acd1a8216ec69985cd1a92396c11c823b075a026c01280410e1e18b4022821d002a17a40e8814319b61f9c76b80f30b3a279450c818d077e08f2014c34708ea2d4c0318421008a18b401486bf0212009424786ad0c3a13a412b8acd050e071a10dc951111e0d1c5a985f71146227c45081b30d5a1874566835f038e13a41d88025091e086a11ec7c91ce508ee1ef83e5017908e65a9848f0a721f8210dc21d0c590586567816100a2011456388c712a205e4495844705dd05ee29d817a841715dc34083c11a81074e78085e3091618220b0cac7159e231c00089510f1e24ac22388a10bbe0584086847504c505860008acf118e228c0e9897d058a0afc15a82b10202009c012846f068e134427483a91592123c3b680850a22079c15086670ca205820e9c473065d0746249849504a106ce44f88a10d5a18745668185829a19f20bfcac90a7e2d4c00a871e810b1db43314029810a00a408040018002228a07ac721085500060008ac680eb082c56e40678a8214cc503400185920b1415f82b100022b4c2d683a1159e014430a840305321e3c223889f114201d40338acf021a040c32980950d121bc2033c10100ce13443e6406785620afc16282c90de6000456985ad0742185456782990f1e227c4508075023e0d1c223840300a20ae415a8101004e009426883a909d22b2429c83df07ca0f843318841159a05fc2e68add01ea2b2c1ef85390a820fac0c2834702a2053412687e3038e107c0338322830b096c04a80910ca6071c173851100dd03d62d680f5017901d608f8347088e2b4c2d682b90d5a187456685cd06be01d427c8025075213a429c83e1038e03d60a687e080eb0f540a3821a80d3111401e84c680030afc158800100d201d4408876d15962b242a786e3012a1b4436d8447048d01d60348001057e0ac403a80690b7e000416282bf0562153c371814f012a02441a3853f030a193403f4075959201d411f80f480eb2b2424b8acd104a16fc15f82b1068e01d41a385bf057e0ac422280cf06ca1d2427483df017901d603a809507120944283828902a2071c099854107921b2c1218ace80eb20942c3844700e9061604a83470a7e071c3de86a281eb16fc371823d04a101d62df82d50da21eac56684e907be0f941878555017901a603a834710420004034876d0c262b24344853f01ea01fa034c2c500d20b245658145001225dc3d9868d071620f40c28243159d061649a839082c31144325415f812a187a0a2c5330aa214b203ac5fb159d01a603485fb159d01a62a0882100020b1415a834701ea01fc04a8689026601d40a281c702c22c6c379834700d2111c1218ace80d3150456587b3057e0ea420f8025036601a402d8ac9092e057c11d416180ea000441085410de60d1c09980f500fe025416282b5056207d40358161094a285c4b681d3004a0e542108665039e19120b0c075058a0ad400088210a821bcc1a38133028a03d403f809505620b2415f8783038e047c1a385410f66125c5088a1909ce20f4422897702c212740c28437083e108c22386650471061656681c707c20f8c0c281d104d619943948935159e252c495426b80c217a42cf80670b9a1e42121c8c70eed08ee2108665039e2b3c53f863884731ddc56741d1877a231c567418594fe2b3a0b0c4010c920e94567414580ee01b40fa4075868e150456582c5056a0ac40a284d900ea285c25741458a8208ec00088210de60d1c09987b3058a0afc15881c7028a0d1c2a085ad042e1a1450b81d103ae0e543ee8665159e29fc5264145828a285c4b686451592199414841458a8208e2099c3b1088e026a03fc7ab0ab901d603f807503e903d622286c881370eb402083770db10006099854100022b2450b8239026600045648a110e1e1c443b68a1b142e0584331884501360c2450c8adf0dde1b9441281510de60d1c2a085bf096605341268145088e1b0401f8421083e1f3c2b0866501ea0f120a2c92b118e2b3a04dc0011592125c56681330eda0ac415f85411436285c0b086630dde0d1c2df8239096605340a283890136111c49588c7159d05863e387c50c95051604a809301220c9c0e38447075a010413540018266150416482c5057e0ac41ed8001111e2b2c1ed86f312ee1ecc33981330a820b1415a8347028a05841a387b3088e140434686e50dde1f2c33285f682c30ec41ef816109ba018c19d83bb05e5051615f82c50e1a1c2c09983db10421bcc4bb87b30ce62b2c0a28347048615043808185064a) (q (ReplayFast.packedGroup 6 0xa1e738850b08220a1c35542538512094a1e1c6950786185c70a4441818e04020afc0410f56057c164434587be0d1221bc40d064110be45086770c9510ae23184b2831306243848cf10349108e39b874282af055c565441d8b8e17342cd441b820e138c37c44198ece1a7c1ca82dd07a9105673484890c521f5473287d90c823c04781840113b6044c3fc8e7a8827336c3e98d3e88132b1c63485ab036d101e3a28591023510060d784b687f31ccc2c8836887e7157c2a88a0687d70d8c22443e980020b5a1edc3910b750f5669f873286df0d0c1b743c5959a350416e8d4906f1046e08d870919e21c1a12bc45504ad099e1c5839108ae16ec133402992d600a211fc967047d04961158124878738c438a43bf9c621d421ddce3108f90ac632b82b0876b195c70d43ad8caa0ac21d2c6551c350df66b0837c872b3584392417782ee34e2005c177001504b60968d36872304b469c438b825a002a1c4c59d08290da62ce841886bf167469a41898312104a0d5c189089d046e08d8412808f06ac02342d185a22b4a0b1c19302c50ba60cd82e8828b0dcc0a242eb8f020baa194c329159d0d4e45f857c867f28a43ad433b8d322b4a05ec01f01790ad615a8ad28417082c5674205840a2b3a114ca7f0c75031e1ba80c6816b02d41b440af8f8202ba08cc44302310766567895103b1003e007822880270664009425788ae095a133c70502cd095e12b81668457046c22741a9959a350416e8266827706a419d812f025a2b1c634811b02760cfc69c845f0a560dec2dd8d2b1a6a1bb4115434586860dda0d4c33b025e04b46b581a9067e04ec08d8c68867f002c69c845686770cfc66e833b089e04b400585b71a72115c22f852b0b7634ac3768ac6867f0cec227812d001635ac0d484570b6e34e219dc11b18d102761a2809d08450c3e508838a811b008400c82e1061e023410c838886572b4c0e784fa858b0b1456943298d4a25441e1432381261a1a190cad30b5e119410f84f486331d0c367861708810c262168104860f17e400e86830a990be622284c885e711143f242f1805e04020c8c2c901920642177c10100661e9a10ec947043904564e1811485d31a941f442d585e22b3a117c373033e05120b1c22f02c60402168ca8304da0ef2164c5710db90a363ff828d159907be5648a17027d055e0f78156858b11dc0e942c39c1a0e0c23c42bf888a03ca12bc52b0e0907ee565818703f501e6564814900f2095a05ec019004202f2088c1110a1508f611e8e7082330ba42f5854302310ae620284d4856b16bc23283f88563118423586171c3106960c481a48403059410040fb99f21d12077c0fb01de03dc56f4255812609542e285a8855316fc18042938ec22b3a148c2310b4509e653f88b9149909d617c830715b909be10c82e105a109ae11b85f709a1099e6a68d6284c709d4083425b91461b12128c683085d093649d82478d261b82042c625010905ee6788acb159233740bd423f85522b7c5278a4c8473285c133421d926a24aa0fdc15903f607d20ebc42d0682107a03cc07900fa075a0f8c7ef15a5009e70686571c3211842ca82bb0e2a39a42448629093639fc32085f51df23c2c155827b032e1cbc0f88f071dea3b7c0898e7b004e399210dc3210a6e0c6426b81048427231c46584fa800f39c47398431000e1f22100c2011595081e412820684171a944a880ea840f1db440c420592a20ffa101c74f139225944dc42018aae055a0ecc8c90f19074e56985cf057107461018797159106ce73884311ce506360e38557065216620b0c8410ad9050e011801f159205242658726826b1c9c0ff8ac88213157c01540f587be16e2079c0930b621f92076ca131052250452a83c681cb2b4c3e28408818b2b4c3e38690814701742af8156804f3804013409b9012183a023c41d05ba10aa022c7710c0d010e5438845144e0efa014c7df0c65009e09a8e4e80030b2415f82b100022b3c0b08ad308e611d40628e87158e31a43068179089e223c723812d1bf2002c2db8d3908ae00a404d8cf101ca34d41bd845f004e2b1c56984651dd611b47898f4112fa1244242857b0a7e3b5c7808e0d1592336c1c1876d0dda11e41058d4105760df432a8e5b1c3238bc38a8e690fb212247278629026a144c70085f50c8239fc7388e730c3610d448a8209052603d2013c8a305620afc0008acf02c22b4c2398475018a3a1c5638c6902f22544447860d089e16dc0968d390016115c014809b00a217dc46488990c96184c1e082c3057e05840008ad3059211cc23a80c5159e2b1c0bc846512a2223c02885f70c2a0e04464844700520ac47438c690c1a113c2db812d1a72002c22b809b104225f416288a10c02184c234877f0086025402286db0c5a1b94195802710de0fa40768142808700040b08ad305620afc1648acf08e611d40628e87158e31a40bc8951111e183422785b7025a34e400584570052026c45080510bee180423488c90c26391c6fc80e51a6a0dec22f8e0d070611e415d8d410d020df432a8e191c5e185435785cd0b8e2d4c72d843d15960d1c08f8f41058a0ad42f480f3008e016c137862d03ea009c0128157075a028c102804281e7391c38a8e6909122b2c08f84651dd611b47898b5312fa03cc780835309161d02079c1090ff239fc32081bd0a26) (ReplayFast.packedGroup 6 0x336c1af83c481130c0c00082d681031ecc3b0407f8e6a0f12035cd4908a9002e409800a805b391c34a40298e860efa005c88f00162b3c348400b81d222640148ac900d6124c7898acf1d0e03043b081871e82228c1c18e0d1bf231a41158cf119f2101c1ed8ac90a7633743838735078a1ac47238695001605dc22b845f08f21e1c72d8e69091204a4566805d072635040ab8eeb0a7e1b14034850b18aa39fc32081bd0802044c73d8e651c9e152c02385ab158d00a6035802d0eda285c061896507e62b3c094805d113e0b1c014810310122b1a035c89900d62b3c45a893b0eee2b1a035cacd005a04a402e806b1dd60b1c100406b805a01ac03f8583077101fe094806b159a01740c383930a763834678800b18d208ac67c840702ee115c6fc83db08be0e0c23c8e470576124c789882100fe04a4566805d030e0e4c29f8acf10421db456386e91012228c56682310b5a0d1c09980c30c96071c173873b071a015436a83ce80ff33743838735078a1ac434a8ac70dd2228c2d5853f0b5a0d1c76b8d41159a396c567806918aa01fc7438047012a152c1b68e4f04863d0420a406b8b5a00b4567882115921db40008ac70dd21bd4404806b0c2a160c2028403057a0324325810d08d21e9c22082d502bd01ae5638e8719e231a466d8e0d001608ac67c840702ee115c6fc83db08be0e0c23c8e4705763b5c72d806b078a1ac434a8e69091218a44518acf10121bd437d86e9107a2114410802d15921db474382c7068e3b5c2498f1300ba030c44f864b05ce1cec0fc8469061e0d5c150839904c6144473f88c7026619047a083e50bea0d64229406b89560be462a404f809e0402031c1c9073100d652e8294805b00b401a8acf0bfe0114325404d868e16b40314035806a04a40c38001093100d601a897d159a00b42498acf0252208402e8ac90eda285c3a3836b047208c432f848d0c6a000409f88a30abe03f4078804102e618f407381710cc21ba440481c50c9604343b084690052073c3d182ad041a0d1c24886af023e10740994035959a00b4094805d006a1014201804d102a061c410823100020c4c17784cd00d606c40fb404d892604a44108ac90eda08c424680010b9201043d384cd00d625940518238806b2b3401685b107ea0a4a016c47d005a2b3c2ff8ac90aca192a016c22908ea01740168187006a10140e782370002158a01ac129005a2b3402e8187072612742d683470462000408c82d705b6013429f85ad068e2b3c463846f158e1bec37a82bd0bee05d40318034809b1abc2e385cd0a9210f40ba875f00c60c2201ac435020900b611484651dd611d42398cf1001631a41158cf9080e05dc22b8df907b6117c6a08acd093a16b47238ed709263c4c72d8acf10422b2466d8001113238341c18479057600b430a858d080a073c7a08e87046e17243d38441009a315425583c50d621a54734803506b21c640658ac702be1bd421d82bc805b08a44be849315921db444c830f093a3b5c7898c6919e208ac67c8407048e2b1c422883d0dd21bec37a802d09263c4c76b849d04522b244be876d1132091c56386f50df61ba441e8845061e11cc6348cf1045633e4203819d0b920224040402d870e098c5678809159a20841188381000216b41a3805d01020cb41ba802d049a01fa01ac4890c5200d4289854b0bea190473f8e711ce6044448a80b90d0607b4023438788ea11cc0c8c08908810206566823108ca3bac2d68e8704c6228c56788090b560e0466d88210002002c0bb84571bf208ac1ed845f1a822b341a38e471cb6315425583c5065a01fc099809507be0f941b68081032201541ac81110412011c0134089888a0224210432d95921db44be8acf0a82019c19689230c96161c279846903f2025408389af091e17a2131cacf057a17dc3bb817512821f22126c09506d9091e5668ac90eda08c45678229070225f4249830f093a231c5268a59158e211441e86fb0dea0af43e485f702e908a656682290a7e085c0c3805d049908a64108ac90eda03242d68493159e08a41238615158e211441e86fb0dea20243bb82bd01d6030c325894105ce11a41878262849b08d429f85ad068e04a4000823102320b5c16d81b10386079c126840508060bba126c59f0a5e17343b140cd8ef6119a064c0cd01920cb41f685411005091e2d68acd07ea2b3c4638ac909261db411882290c7e293452c830f043a1ee207fce01070d03a64208ac6818324ec123882102f203fc06080e9049912ae30c835e893b2b3c0bc8ac6892717cc249432d819a03241964493833e110a03ace711ce6044421c843100e9118639a8460891f245435b448b8e6a1d9a214c43504110f0e3ca82d483931e5411e416f81ae1dd20b6c0cd01920f3207fc8b502da05e40e480ff02e1055e0b2855702ad0306060816e870f0ed41e140359c8e0e1a016c03500590d5e0668ac909d60d5a123c0cb0192091a0b7c0c902dd0c9623a832482eb0d1c2d6842882df05d40b7448592d618ca23ec1870252000424c4421868e16b42104477800235aa237c723114510ae18f842a88d72b346a082dd0a19119e1c1869488c70b7430244619a92115616e869e889f34ac20c41f3812607ca039c1ff00a601ca1d2ce010749091e4108246888711b40a243ff959e256c1ff43679c060d9a208ca270cd5))))) (q (q (q (ReplayFast.packedGroup 6 0xfb40d682c305763c4c6a08d4905ba2b3c72d85ab1d0e01cc2a5877906d231a2061c84103d615b44504027958e2b3c0bc83831c1a31540d58d2b025a336c0c48d6b04ae11e4565822f1e2614ac3828009158e16ac72382bb004e031c63440279cb62b3c7068e87111e37e4358869500e6152c34f815f0cba14743fc811280132b1c0048179159d00267438ac71596030c0048d2b18aa336c0c48d331592125c6a08d49159a0b740d5812d0a560f143b683ed111e37e422f89770b563bac76b8e47159e396c4638777043a177c4a08207045e20f4789830f047a112c01380f081872b3c72d80f905ba0e0c7068c55035634ac0968cdb031214ac1f6888f1bf2117c23c8d6b0e0a1ac43c38acb045e3c4c6998ac70b563bac76b8e8702f2391c34a80c3159e2b1c5658179068e231c3bb844705720e0c706888f1bf231540d58d2b025a336c0c4852b1ad61c143588e470d2a2504451821d1d0e29fc72d80f907da117c23c8787045e3c4c11289771a662b242d785ab1dd63b5c0c882110416049c32c80f70c4602d4201858d07361f440e78c690d6a009407483af0a960f947278cf1050e399427282a50efa1d5c35e8348818735046a4869f0a96393c73282630c821af41a487570bf20da463440b58d4a06442238941113e0db421380950316246c098864b061e02d456f856f020e20bc06140f9959a2b1c5408acf118e084472d8acb032234fc1c18e0d18aa06ac695812d19b6062429583ed111e37e422f84791ad61c143588787045e3c4c4bb8d3315923bac76b8e8702f21ddc10e8e47024e250434a80f719e2188c0d284190a96393c73282630c821af41a481a281b72b3435288c7150225dc3bb88a1043a227c32c812712820db40c5813102060c3c21780db07e204dc07c838a8167233c05943158d3e105c18a40739dae096c3148eeb00e50c5669584190d3e147408a43099c02385418c83830e85044e7758e0d1dae119c16d81131c9e178c20b83830845068e7068785077d01ce7278308807700ec039413d95a611b4221813d034613e2117c5f3045d0aae76b87190a160aaa0a2c19f062a05121fec45b125508be236822e87eb14fc2d78347002a1bfa1f9c4d7043219a21f6c12d04650ce6299837306860f7c1d843199dd63b5c0668338852b19042ea86bd1dbe128c2a98294855b380428c8e150c821d0c39c82ac86273bac76b8e711ce6186c1bf891b0bc6391c18c43099cca0c242728312877f0e0c22443099dd639c430d837f0a360c2212ec25d15a50e7632c869086933b5c12d84bd0c521ed42518edf0372154c77a84c3069239c4739861b1e0e246c2f142ad8902175431482ac8733315420443938b7e1382156cedf055905560aa82d085273b8414942ad852606bc156438f8a9a17e20dcc4a3037107060e083a881e703cc56781f195a6231c4bb81f0852b08a414a4381814a045a106cd031a0a1884104820d07010c4e32086bd090217543148edf09463bd47868312870f04a43c542b7894e0e1a155c6bd1e160aac24085d50c523b7c0d78ef5056d0e364a8866e86bf1d1c50b841a8323211c4ab841081f703ec0c441259e260aaa079cac7159e05e407940759bf203fc03a40f3958e00342228125021a06440e780f2824b223c2228acf0c96042c35088c9057a228c049834706ca11142d6834706be1fcc20f84030876049408241eb959e23140f5438b907e211c56f4389918e18543eb40e1825203821c3c4a106ed0e06216843315b90dae50b8a1b0a821ea20b8c171097909de76b827680eb152c03a43399c9e0b6e19c8f011e06143c12d86291cca098c32086bd09460ce41008f03022e276c0e487f905b5064600681cf03210ab611482ac852b0a5408b427b90ea0ffa13bc2770aa60aac0e4827b022d03ee2c880fa86133b5c73282630c820c2435e8edf094617541008e73032e246c0e485e30c05054e0e4811680eb393c19c400380ea000c0a9431384020c4a19cc25b1cca18a4131833886bf111421041258026110208dc11b0b2204921abc5190673126c32086f6865b246c08a411388fe1464314811286270c4c0cb43199c9e0932189c2ab03910c2676b82770aa60aac0e4819704f709ec176c4a3051a09f477542db8baa0aac76f855285af3b7c13b41539ce239cc28584390862054a126c25b1cca18a4126849b0c8208a435e82ad822e3c2c14ac2ab014906be0d7849e852706bc77d428d8bea127a13bc5f51df5098e7358e8084b739a4243424d9cd23a02123c38b08b108ce1c5845684533cfc25c40a59e7e0292100cf41097107b67a0844c83933d04052418b812a0e720bbc18b02ed00d63d68034838b080456541b784ee2b32063c1b10711003600680c6815f02c405741b183120d7a099c15f0ff10496092874480c70e643c980628133026435940c38c861b7a035c1ab19f204cc0db80c300d504562a28683022905ce2d78173046505de176855f0a220e3c12d41738b5e1a2a0b8c3830891057e6ab828d1aa9055e0118021067104fe00c801b067104ce1fe8188822b19fc10441138c823d0438d40699446283408a403d807a11141a38069168a1baa07ec0c31a9103c63bc8c6906d103a63b3845481cf0c6472740cb99f2101a064cd4108c22b32061c35f0b221cd2060cc6902362b1c2d586b5014708ac1ed807f0a76) (ReplayFast.packedGroup 6 0x1a7c15d8ad308ca00fc569834704fa3b5c26d84bb00ea0e8c34e403f87b20e1425f8648805f13bc29c820e80472b2c003800915a6155c001805307ca009c1c98ac908ba00bc0008ac700461014190889f159a22840b0402f9596001c0048ad3045e3c4c72d8e87000631540d58d2b025a0e4c66d81890a5604fc00e8e471c1a3b5c6b582570e0a11e415d8ac718d216ac44780830a960334727825b1cca18a4131864104ee3b7c3da84bd0eae33c41524023846e012a004cacb000e000c011855700a60f94013845d033a2c9c2e48223158e2b3c045810b0aae014c1f28027068e006c00c85bf118e2544004888f048622842fb802f00920ff2017c8a3113e187c01f818d02aa028429c853d159a07540b282850ba606da011cacb000e000c02983931592008c5638497159a0c0c0e24023800e2b2c22e85570006014c1f2802718aa06ac695812d0726336c0c4852b159204fc723827d1c1a3b5c6b5802304ae1c1423c82bb158e16ac6348083159e38340668e8707ca0d1c029813f111e090c46388a112a237e42a584471146227c72787f109d200fc1ec8f13005e14e429e85411cb605a4061824d020215647388e730366137c0858acd08720bfc08487fa804f0d3c1b883d8804711741f2834708f62b1c5678009911e090c22388a305720bc4274400380062b4c0038ac70012008c013843704b9009e1c98ac9159a009a011c00315a6002472d861b158e3a1c0038c55035634ac096839319b6062429583830b56391c7068acb1dae35ac11782570e0a3c4c23c82bb08fe18a44478df90d621a5428c864104ee3b7c2ea8e651c9e152c0418c6880132b1c00385bf00062b4c23284ad07262b241a38acb0aae0c7c05e81730b8204142a08147069a0dbc03d8697159e10d42238385159a1ddc0c68a8d05d223244d887fc80072b1c001800707262b242df8acb0012024424b8acd06060a2410c81d5159e016c30f824280130e4c56485bf092e2b340048465159e177c3484009863e155c2568105159e0d341b788a10d2e10d400486908007001c5658ac700062b3c04880210b7e090c30f843b00b603745668219060605943594003959e2b2c0038ac7111e37e41a380bd1e260c7c7438e470706383462a81ab1a5604b41c98cdb031235ac12b8479057614ac382845d1a6616ac2df827d1dae090c45088c7088e227c03d80db004619740a684ad095225f429c853d05a22b346a08219060605746a483370d3e396c2e980030185036e72383831c1a06ac695812d19b6062412b8479057614ac382850b18d2020c06d40dd918e2a0c10840db9cb6030a03dc3470aae01ec23d82b90f35030e06682ac817b14cc215407b88ca16fc256834702e6071c082834d07b208dc1c282b880e70c7c276810480130b3c1394007959600240a7853f000e2b4c56383470b7e0ee4254897d159e16fc0a782df0a7e061c0ed888f118e254445186790bee135a004cac7001205e45674009959e02f40048acd043231540d58d2b025a336c0c4852b07da34cc1e281ad0586391c15d85bf068e001c5698ac71d0e35046a482dd0706383444782430d2237e422388a30bbe1ac46b586950d3e152c72d80731e2614cc29389fd13de1ae4353848300f61b4c11d40bd959e2b2c0048acd043231540d58d2b025a336c0c4852b07da34cc1e281ad0586391c15d8347000e2b4c5638e871a82352416e8ac907063834447824311421a446fc84471146177c3588d6b0d2a1a7c2a58e5b00e63c4c29985a513fa27bc2c786a707960f2401280dd028a042c30740b58cb218e2041cd2b19b606246998ac9018e068418a40739dae096c3148eeb0626393c28c8e65052900260048ace80670b8c08f4009800e0e745694007800e14fc1a385af029e12a411282df07ea182404183750066071c44783aa800f001c5638179159d001e72d8acf000e391c0048c55035634ac0968cdb031214ac6998ac90b5e0e0c5638e0d15960fb4117822505663c4c4478e871bf2117c23c82bb004e2b346a083c505ba02f40c28d49038e01cc56780430eda223c4a888250b1225dc53f88c704860c3c2fb85df11460db41038a4d09d2025441e80ef0f561b9415e407386121de46958ac9004e35042d58cdb18aa0da4634402783d605844504007958e391c0048c55035634ac0968cdb031214ac6998ac9070616ac7758e0d15963b5c6b5822f04ae1c147898e8708f20aec5678e5b111e37e43588695004e0b7400382db1c9e152c34f80c718d1001e5658eeb158e2b246958c5519b6062469980091c8e35ac11783831c1a06ac096825708f20aec5678e5b0a561c144478df90d621a5401383031dae3a1c12d862912a23c4c2f785eb044a0d1c2d785850af216244bb8a7f118e090c45083fd0fa208742fb88a3113e2504026842706d60c9c106853919e2069420c854b1c9e399413186410d7a001c56788c714fe25dc108820b0cb2246405a4007862211ac0e382ab0eae13a425e802f0f6a04040dc8351098607640ee81310ff610e41878a27000d009e76b8e8704b618a44478f130b5e34fc6a480270b12036a013c2db1c9e152c34f815f082e197428e87f90bc60d5a004cac7159e05e41c18e471c1a34ac62a8cdb031234cc0d5812d0a562b1c5648acb0012009c06183c50eda20942698acd027a223c6fc86b10d2a)) (q (ReplayFast.packedGroup 6 0x19040de81b5026e142c2ea8e5b1cc903f60bc8951106207c42d6834712ee29fc46385890af203f422888a10bee150429f889f0c9605d43fe81310cf615d410a83d105aa26bc19e40e78c82186c10040c99ad631540d58cdd0312099c6fc83db0e0a0eb4564853f159614ec56781f10b5a0d1c0278e871a822b345638c690d6a16ac0bc80c91c8e0e9407f80fd02123bac09c8ed719e20d8c1b380e700a602bc3148641036a02f43ab8898827304e4706889882732b3456781f1009e2b1c56483470b5a14fc07e81091dd637e46b58c55035633740c483db0e0a05e47238acb0a761ad406480ff074a16ac6348267075a3a1c1c18d410a8e1cac02980af0c8206f40db844919e20d8a07ec17912a207c446385890b0a22842fb88a3113e19ec3b087a880f3126c320822880d3151c39580af1cca19040de849b02e6045c0e481a10eba02f42ea822d0891013e6b58c5503562b1c2d58c690206099c6fc83db0e0a0eb4567804f159a07c411881791c8e25447438e5b03a63bac12c83831596350407e83470462061c08c84c5052207340e580690bee185445180790d5d03f666d86b501d204e422a80ff113238342a3872b015e19040de81991dae03f20ccc0ff0a8e06c43958f011e0602bc73289db0a1e19043fc820081fb37e462a8cf1113238342a3872b015e399432081bd036a09340db4079883a0eaa034c3a7045501461f38068809f2b3c0f888c7159a08c45658ac712a206cc2fb81991bf235ac62a81ab0386336c0c483db0e0a2b3c56381b31c8e16ac6a086b5159631a407e8259159a115407f8383113238342a3872b015e099c23c86b100a60d1c67888c712a217dc228897703e20c0c743821d1142090c30786411146250408687690f6e07e415387610bb604ac76b8a5300a22b342e7847b0ace013a028ceeb00a2289c4d486231e060d8c03c419984ca0b340cc819d039e092c21040798eae01e2028c5ad0ffa019c1858051004a073c1b541c3959a2b3c0f8823115960c0c14884ff159e231c29f81f1158e254422881b30bee228430788a30f6e014426387610386085a12ccacb159e07c45668ac906060b4a126c5d50eae08b67388e730c360cb41b1422b8522072c0e683a884531af40b981a10392045a0e9c46503a5083e0848eea827305743cc80ff1ce239cc30d84290191042611887d7071211ec09c84050eee08dc2238108840317540dac1b5040104963ae84a302e2045c05281a10c220492106c36701cd080676b81d483ff009c03941ef892a12941d041d98d7a0a340ec41ed8e8e07ba0eac2d705da05cc0ea811683b305c40d0838083ab07240d0812504fa3bac29a41c5852606820d9ca5f12ee114413c87b70c9506c63588547005205840d886291c8e126c1bf81b280f3190405e86bd0a6a3c1c03c41b18e56014c05781b080f3128c092807882a700a43958053015e054a0e0ce470e55047e534811e82bf3a1c44781791bf21d5c72380e7017a014c0578641037a06d2082c5d5017a39c430d8757086a1faa07ec10301f901e60c18163022d014e72d815e806f2b2429f85af029e01e401b860900a604120d8c629093606c20d1c18d0d2a146432081bd0e5a1cac73285d50eba128c0b981a3032d06e61d280290a8e226470640b98ace10fa041ccdb1bf238346788acb0106151c39580bd1cca1d5c2ea82a51ce2186c106403b95962b1c3fc850b017213dc01d81290e260e7a042c8410109054e314864102a506de32080bd036900ee30d8111038e00ea0dac75d094605cc08b81a383920c140d041538d7a0a340d181a102a506ce28c81b182e619040cb86bd034b06840e440fb835603ec56540cb959608ac06541259e1a04920d1cf0b03d906867858124831f3b8477a418d9c060ed20c1cf130e6105ce789820082e33c4c11441639e260bd20b0c78704b5057e1dd825a82bb0aec12d415b8f0e11fa0acc787090105560d8837a82931d0c7284005800a2b2a077c0ef1591051e0aa8ad28147040c0514039867200e2025c04b159505161c68ac6827b0fe45654139845a063a09bc88f08dd04d65278a751499047e4a08a13078d04763d8860e82370d1c29f87230c15014e1a1860a80572b4c5278a75076d009e565855707ca014c01580270b9103ae34185450fd1001656682190606059400286b30f3a04e407540f79a562b2c62a81ab19e203ec6998c69073203da089cacb0aae056c1c3835c81f32b2441880f8821313440b141078ab606fc0e0410382362b2a07cc76f0c69026672d809881ef113c29d808281e32b4c4b683bc8143056405040ef8592010416083590d1e07fc38b86da81d306c46a440dd8baa1eec05e40db815e1902061c11d078102f6260864e815f102c13140a18292060a04cc1710369024623b84f080f72b1c4a884fc80eb0374567405b9a56336c69f8369159a2b2418382a4807f1cf401f400380062262025cc5518d20e641fc40499592086416f813504b100fe3b480ae805f02fc08a402384f62b3a001c003158e05e45674009959a059418185cf00ad001e56680990209000e0118e871596001c2ab800307ca00bc0048ad308ca014c0138c55035634ac096839319b606242958d33068e04fc7238e0d08ba067c0ce85c91cb63c4c195843f057217ac2f782c70b9e10f414d8d6b1a7e095c3828d4908f2) (ReplayFast.packedGroup 6 0x155c232833703fd01160db8eeb0b9e119422e80b88077000456682dd18aa06ac695812d035235046348ac70b56040c28183791ad61a7c003813d0bf206341c18acf02f2391c34a888f1bf2083405783ed035a0ac41b380531d0e19040de8acb0606000c564814305a600bc44c8757041e06da017c179111e090c2c488a3088e0182009ce5b158e25442d58c6918aa002c0b58e470e060f5a005c16b097a007434181110985001e67883988003004c56780010bfe227c0618ac68003004c00087af0f62192a000cac700262b3c0008ac90eda208440c8acb0016228404d846912a2013c0228acd159e07c4009882100022b243b68231005e0e2477588190252202456588a105ce026c328812b0b5a001c1a3861500aa231c44c8e0d111e37e462a8cdb01821ac46348383035606241ed803b08be11e467885ab1d0e350476b811500d2011c2a3402f959a0e0c0038e47159e00045648013113238344478df918aa336c4108acb01821ac434a876d1012206445082e7061e026c08681ab03120f6c01d845f08f220f402181291d0e011476b81f1043a0a644a0823d08961ca40ac8629005e073c72d85670a323bac03c402f959e20240008ac900261db441088191596002c45082e7107a010c10e830f05322504394844b113238344478df918aa336c06086b118d2026c328812b159a0e0c0d5818907b600ec22f847919e225442d580071c8e07c402285ad068e04a474382311a823b5c3eb80551dd6054c2a38047005e03aa027c0b70fd9001e5678179158d000656780130002205c3b9877101362b1a000c01300021ebc3d8864a8003228c62a81ab159a33c407d83db159614ec1cc807f00262b3c4478df903e201144108001103204a40fd8057046a2b1c027880900e625ec44c8e0d0d62061c0bb803b08be0eb46a085ab18d216b41c18e87046214fc76b806308ca11cc77582ef00c2111c12184f300d2151c0238cdd0ca204ac0a7800701160272030c34700c21c72031c97b023216b41a38acb0a7e085c3d48151087a111c1e78243025609042d0827f03e9015e0bc8ac6808b004c56780570bfe01143254061809a071a02bcc55035600ec6a08acd0026208408f8965159e02040f88ac718d216ac0218951111e040c5658cf11bf20f6c1cc845f01460eb41c18061159e2b1c00980570ee21dcc08e809a80af004c02b87af0f62183c450405791462b3c0f88acd158e2b2c181823103f60464447880900e61214095818703ea07f40318acd038e107402b40638a7e0eac0df80c880c32b2466d80f90eda226411c8a170e8e07b42ec8001060619b470688a3113e034403180410d621ab431e88091032192c005810d08d212140e787e9025626cc05f8eeb00d6391c1a385ad0d2a05647438055022a011c2a3872b015e190415381b50baa396c732405580aa018414040c980262b3c0408acd158e2b2c1c185ab18d231546788399014625944478df91132383435881ab02060f6c01d845f075a05e47238695060607ec0c381770a1605640f88235009e08c43eb8eeb1d0e14ec6a08cdd008e151c39580af0c820a9c0da85d51cb63992039c60f114101ae564869312ca29b40f680d301c60d7a01dcd41159a0b7412340358c5a08dc0e784ce802700d40098acf0bfe159432540359cb60d1c56781f10b5a2b2429f8035064a3b5c56385ab18d231540d58103072233740aa82331ad61c140d6801300760e0c44c8e0d0586013c0358eeb159633c40c3853b0bce1dec743888f02f237e4723854701ce054c05b870b06b203bc223880080d716b4232869d097e0fea027c951080a18540e7888f04d500ee1a381f10b5a14fc1928119158e25441a9888f118e01d42fb8acb030e228c26884d70762073c1f083e302ea013421c81c709960a743ac81f4806b2b3c0098035060a2b2429f8ac70b5631a462a81ab02060e4466e8155046635ac38281ad03e2396c1c18acb19e2061c29d85e7056222647068e87111e05e46fc8e4701fe151c395815d015e399432081bd00763bac0da85d51ce239cc30d8435100d00ee56385ab18d231540d58103072205543828cf1159614ec2f381791c8e37e407f83831c1a151c39580af046606b4158815d1d0e19040de8e65030e14fc2d683470d4a254423281090aae052c69f803b0f0a17543ab81af097a05cc261811705260692013c8f10405004e44780c9159e07c40278e8707062b341188df915960c0c6a08d6b18aa06ac5638c690b5605e408183db0e0a03f40358cdb01d211540dc80271dae33c444c8e0d002631540d5810307b61c141d28267075a391c6a08acd0a8e1cac029806902a602bc31480b70c820d640ea801d07d602f2034ce471cb6039a013cacd15960c0c56781f10462013c0648ac701fa22640098df907062b3c0f8804f158e35ac62a81ab18d216ac08183db0e0a35040358cdb01d203245668455037205e472388991c1a151c13383ad074a014c7438cf1060a2b2c181823101fa396c03440139dd6155c2e78165001211943eb8567080a073c013801300e5039e34a81610c521cac0a980af1cca039c2f1406b959a2b3c0f8804f158e2b2c1818231019203f40848eeb0a7e35ac62a81ab18d216ac08182671bf20f6c38283ad02f2391c1a38e870706350467881fb113201ac70683a50372151c3958053015e))) (q (q (ReplayFast.packedGroup 6 0xa4c2618133001500ce5638007004e021456780091dd600dc0118acb0aae11ec2d88225151a0cc420286150b920ca416c816908ba119415a8033006a0fdc2e5859b062d00de0008003004e2b2c5678ac712a2001c0c886a5151a00247758965007e231c4508243043a11ec2ab860f1282049c08580b3149e172414786c1025220fc1c5817d055e288c02e82a103ce270417e80510e99009e0038acf004e2b4c3488658804f2b240048eeb0002089416f8acb030e00da012c157027e0a8a004cac7000e2b3c0048ad311421a440f5826c802700fc325400980262b1c003808500262b3c62a81ab000234ac0968c69158e16ac081852b07da35ac38281671d0e05e472380f70562005401285eb0bde223c44c8df91c1a0e942a380ff07061cac02980af0c8206f40da8e5b0012020a012cacf0026005462a81ab000234ac0968c69158e16ac081852b1ad61c141f68167000603dc158817919e2391c7438007151a0c140118e0d0706033472d815d004a18543bb8211088e24fc6fc85470e5600ec7328641037a126c0b98197039206843ae85d5020a142c4008cda804b00045678ac702f208942d58d6b0006004c07b85b1002a008c70683831c8e2b2c72d8033068e33c41cc8e8709f61abc19881ef08e612440128c5503560004695812d18d22b1c2d581030a5635ac38280cd07da059c158815d044a001c00182df05a6168c0c381db025234fc2858145027a0e3c0d14025804e0ae431b8421009a175c2e48095038e0ec41d9802504bd009e66d8c5503560004695812d18d22b1c2d581030a561c140bc8e47019a0fb40b382b102ba3a1c0038003087a111c3bb802703460a9402d8d031a0a18842e385cd0c55009e5468e73004e1fe2011c001158e000c50b8007113a0cfc3b48601004500560008ac70006254400382250d4a259401f88c71142090c10e860f128219640938471026a062c14786c10d9a1b2c1c5817d002a0b7c2924015958e000400185b1142e001c30f899f02da0f341e1807480272b3c003801315a619643484013959e315456385ab18d200046958cdd018e2b240d5812d020614ac00383ed1d0e05e47238013111e37e422f8015113238341c1847902f61d542a3837d0d62396c0044013959e2b1c0bc8e471d0e000462a8ac9035634ac0968c690b56040c29583ed1ad61c140b3817b0562223c6fc83a500862b3c56381790026223c56482430b12111c0304043913238342a38e5b00110056563884112a21a94121889f04e20a3c124851e802700045638acf1592046411289510b62001c001896500262b2416f8225159e2b1c4a880070d4a2a3446386591596168c07082d28027004c0008ac905be08942d8847b066210140c9803680272b2c169830d04d204a43ed805d0ad6157c0bf874d04260812004c3830d2a057401d872b0c82399415381b5068e14fc2ea87230a15001e56780011a56350462a8c69158e16ac0818503159a0b740048007027a1de44478df9035604b40d483790006050472380ff0026005400080090006259406280e50c9500566b585f91d0e083406d401380022b3416e8c55035634ac09681a91a8231a456385ab0206140c1bc83ed035a0024003813d0ef20ac400188991c1a0e0c3bd8013159e223c0a08df91c8e151c07f872b0085004e000800300122b4c00a8899070638346788acd158e34ac6a08c5518d216ac081850305ba001c09e877915960c145678951111e231c53f81411bf217dc72385470e5601146b585f91d0e1d5c45184c101ba04940d783471dd605c42ab8117020e029466d8012808b259406280e50c95010e02980af037900565648001158e2b340048ad30006259456789510bf6231c32385f71146170c29f83f280132b2c566821f00860c0c0048eeb0ace1f5c22e81ce80132b345638acf001200046958c551a8231a42d58007027a0b740d5812d0352040c281837907da06b4001888f1bf20eb43bc83a50086011444c8e0d0a8e005466d8383005205e4723872b015e014c7438641037a33c40af81b5081e00742cb850b0baa396c73240138026071200ac0010006259450b876d06c2228c44c888f12a216c4566821f15960b7402385f901220c0c08c818705be1f4c2f787db09ee1dac1a0871d087a17dc30a853f0516005435d85b50a0a09842e84047800216c4566821f04a60e0c0148003111e057c08d8eea808b2b2400085b115962b3411a814f0a7e0054024831d069600d2021cac7159e002402180010006259407688c7008a1db4450889f061e09cc103883d043a08fa022c001158e2b3c4478acd12a2231c2fb8ac9114616c429f83f280771464057837f038100be0a480af1cca06ea004c001159a0b7462a81ab1a5604b40d48d4118d22b1c2d581030a060de41f681ad1ad61a7c1588acb06062b3c1c18003000e04f42fc818d1d0e05e44478e471bf21a541068367015e014c32081bd11321d5c0228001159a0b7462a81ab1a5604b40d48d4118d22b1c2d581030a060de46b5869f000e04f42fc818d07062b3c0bc8e470d2a223c6fc820d015e0fb40d682b106ce014c7438641037a000c182803b11321d5c05e81af1c1a33c45658303043e090c4638a7f088e00245668acb0606000416987d3005d002666d801305260d1c0d082b902c6045c0c18f07031e3bac0b285cf0012) (ReplayFast.packedGroup 6 0xd1c2d9800f00220ae400d822505c200d40328043046e00ca00dc00f00d60002007c0210002003c01b8acd04320aa2007c63100020be430a800f044e0ef402482191599003e56380210002223c1a3844511460d9400d86310b6616fc04982e100c6019402380a7038e03d426b81d7086a14f402c8acd050a09d4067888f0002111426b8541003a2b241a385b3010e0b8401f851106aa0f7400780ab04dd00d617080348063227c018805a801f0004007401d803a223a018c0b1015a01a200ec03d0001003e00b8445012616c40078615080610145678341083e025c21a801d0336228c1cb83af00620404086864b03d21a84563401d802e111404985b10682107c043809711460ccc5654017802e012c027864a802f1a4456740118022005c00e406b85c200543fb405d80ba086a021c015008501a6024835a80b7012402d4037800200dc5694035802a00d201dc03b159d018e00a862e80c30dcc000405f811a005600a802680bb00540134025804a2b4a02dc0b515a501260248ad280b301d456940578bf62b4a02ac1dd15a5014e3e08ad280a31f0c569404f8f8e2b4a026c98515a5012e3e28ad2808f141c3c4402b8c961d9446d8470801f003c2124021802a009a00fcad303ca191a006c00d15a5006600c801f0042017a012c8c7159d00760e782be800b0014565400f811e07ca002cac70a762b240078021022a00140008d031a0a1a0c0e88acf0d360074567869b03be22d415e401d803a185417c401d8b7e024c22287f30579003e567804b000a000429d8ac9041209440468acd003a2b4c563817900960b8400782f9080a100c220401d959e011c463820b158d004e4638ad2801b231c19d4005800a18540068ad308da0b92006c005118e2b3a002c053033e340c68281d1159e0074112800505c2013c5638acd0d4a254402880d90f3e01240068244800b067c44c855106e600145678a8d0a762b2456389510416009417d4005959e087429d8ac9000a29dc543862312821ddc5634005800a2b34567889906e6154429d8ac90006285c4b2819f00a61a0c5638951004a27f44fa801300990016567889906e6154429d8ac90006285c4b2819f14fe2b1c4a8802513fa27d4002401d959e014c0cf8d031a0a14ec56487a10b262b4c44c8551003a0b840158acf00a900ae02b8acc803b000c4bb83730c8e0cbc53f8a17005629540f089fd13ea196401280058a762b24341801d000a0bea02bc219009d015645089f905a2227a029c89900aa014c0cd85f315a6145c294853b15921a0c00e8057159e000c4bb869114fe285c4fe888f13ea19642fb84d7041209440878005800a013202bc04b05c20154029819b0be62b4c28b85290be217b43108597003a2b3c53f89f9076e0ef42e1822704aa1964566805f050a027c1cb84d680ab17cc56988c7159d014e2f98ad300a6231c56740538a52014c5638d030a460f4c02e83dd0be62b4c29d8ac90d0634140e8804b159e29fc4a889f900ae015443787e880af17cc1de82270be217b4170829704a9014e02981690be60154567816915a614ec56489770ad229fc32385c300ae008408a86a901ad015e02582e10a762b2400e82510f4a2b1c1058acc80ab2b3c2f98ad31a06341429d8ac90f421a0c2c9801d000625dc53f86470d22295452781e101ae19644fa82fb000a05ba029c5f315a6231c567405182522104165404f833e02242d34033838e162a012cacf0002043c03d802501ae04a402e8032809b000c2718acf137e037c2984037802a0b840498049029a16fc191824f006e013c113829f12ee013400a82e10646089c565804900b206740fb83ef158e1a94567404f80e201b4127404d8126141c3fb82230cea0cd4179404b802a009a01bc077006d01265418ace808f2a0c56740459bf20e0c09d84788087088c2f28100807f0864090403780fa093a01ac2210de1000e0018027804e00041178aca806701bc1414027959e07c2012cacf0176013a011c72d070600a200dc5390ae500560798aca80272b4c11882c480130b7c0ca83e90301001e01285f88003228c003800115a62b3c3488658800300240008007158e02140a18aca80032b1c00380091596008c56786a512a2391c6b58c5503560004695812d18d216ac081852b0e0a000c07b8cf10026063412b82b1044a16c432e859700360c1444c888f1c1a37e43ab838308ce1cb410684c100a602bc04c81bd004e336c00a8e5b097a3a1c0db80bd1dd606bc0b98465022e07240d082930986048c69f828709e900560048acb159e00540a140278002050c001818705be044c18d8eeb012a009c74381b6804f00040018007007e11c43254023958e05e45674013958e16ac634865d0b2e34ac62a85f9054a104c025400b891611541ea83948013001c0008003159e009c0048ad30d221f0c0094009800e2b3c54680091dd600045638acb08f6155c019800b080a18542068329038e1d3402c845d0201002e00080091dd6000c0138007006e2b3c56381790046396c62a81ab1a5604b463485ab020614ac0428d6b0e0a03dc7238e0d019a0e0c019888f1bf2151c39580af07da059c158877b00a63a1c32081bd0bde17ac6788305001600040048eeb044a2b3c5638179111e16c43a9811a8017336c04181af02e60c8408b8d3f00b607243ab81a1097a)) (q (ReplayFast.packedGroup 4 0x228c00a821905c2014c01a803f01aa170c1758019060200e40078ac711b225444954009959a0024563800b001e00340268acf009200740158ad2801b002456680308017002456689f9006100260098ace80071784000cac7159e0024565800b159a009c00085bf008e004c4a885f70432018435c80250006094c2a883e107c6071c02e857f0142142405482fe8007000c5678951002617dc000804700c2163c02086b9004e002c566800d133e266410c85bf00a200044fe405187920bdc0c2823a804b0024595800080130144000800b159a2b2c1818219001219c417b80031592285c5678533068e0094447803f12a217dc35389fd133e0f22029c01d03c5005e00e801680a3007400b404d803a0132027c01d0c6100c600e8030804b0074012400d803a003200fc01d003d012e00e81d88093007402c4047803a015a021c01d028d00fe00e88048077007402a4037803a191a01ac01d0d2100ce00e87f480270074009400b803a000c567801303c603c4450805100a6183a003c5470d62396c003800a803b2b2c00e822f001d00765638179159d002e72d83830075001e695800b0a8e008c003801c805b2b3c45a82bc805314cc1a240218d522b3a00ec0290075006e0ad816106fe00b2008cacd1a82118a007c0010042024c2df888f088a) (q (ReplayFast.packedGroup 3 0x864170800f111e16fc37182a9068e08ec56483770a822b3c3fe804f006e00d456380d511c600b2001c8a3111e00040498003000d001644c8004800f0004004821905c2005401486c6800b2284005889f111e228c0008009002e2b3c0198043001a017c6a08e0d008a37e41c18e5b002a34ac10c82e1000a35ac222803d0d720d1c1918ac919b6003c1b283b1056e04c4097871900ce3b5c09681a9003e33c438288e318d2008406587070d6200ec008873308d6001c00d89b10a8e008c3ab81a71dd600bc025400b800211140278acf00160036000800907be0f9400a821905c21e942e1803680170024000888f159e) (ReplayFast.packedGroup 0 0x40098ace8003000c0008009002a024c002855f1146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080008000000400024000000000000200460a0000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080008000000400024000000000000200460a0000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080008000000400024000000000000200460a0000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 79, 85, 86, 90, 101, 154, 157, 174, 203, 219, 231, 235, 250] 0x4000880080008000000400024000000000000200460a0000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j3.mp hpred)
