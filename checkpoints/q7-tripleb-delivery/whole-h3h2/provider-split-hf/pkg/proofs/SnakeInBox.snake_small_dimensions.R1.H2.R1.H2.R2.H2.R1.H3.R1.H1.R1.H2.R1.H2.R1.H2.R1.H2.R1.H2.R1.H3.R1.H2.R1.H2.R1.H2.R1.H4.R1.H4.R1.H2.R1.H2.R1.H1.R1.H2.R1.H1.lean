import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19623c45883) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de39c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb6d66234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3344)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021f43685d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1da394668c5)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x13625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcad8e240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744c821) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e80c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x120810)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x124818)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c71863)) (.fork (leaf 0x17626c4581b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16626c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x121892)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbdd742e6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10215d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1131ab) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1141d3)) (.fork (leaf 0x19626c45883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb7d68236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1c629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11a804)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x123816)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1a625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x10e1a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10d1ab) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc33857) (leaf 0x12681c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844e891) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c234466891)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469855)) (.fork (leaf 0x19a2444688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1101d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2342)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844f899) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c15d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1101b1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10f1d3)) (.fork (leaf 0x15626c45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e478881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17e27c4781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11b806)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x15629451883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb355f2bc)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10216d) (leaf 0xcb58f240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e88c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10a163) (leaf 0xb155b2b4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120890)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235469895)) (.fork (leaf 0x13a2444688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124898)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b857)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5563234)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x16e2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd4da2246)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11d80a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x10615d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1171ab) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x105175) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1141fb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x122894)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239452865)) (.fork (leaf 0x1422744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1181d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb4561234)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x140850))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x123896)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc3785f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de39c678c7)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x15e2a4538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121812)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f1ab) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12581a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227448821) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234466891)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12e25449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xca58d240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd85a9248)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e25c4781f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb6565234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbf57723a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b45588d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa464bb897515150a3e50f8a1715150a1e3a185090a7d0a1640c881310050a0651e8a1f0ece295206fca750c3a037c30d427784ee29d213fc7b1020a09f64b48b4712d909ee07280e10c31097612e8a7484f3141425f427781ce038c30c427591d60b52139c28715a60a22138c123043e1f543c9880484df29dc1e2815c84db3a7c1c28ea084d7203c40a880284c7200459d87fe84c33bd40a28ef684bb0344069861884b71a9c352811e8497217c12542598e562cb439842558aca2c3c2b342538d421a7c08f42518e86142429e424f94f606340de424d8142186a125c85d023d058e0b18a7684931d3c53c4247813603840914245906620d454542438a7a2c3c29d4241904e2cec412423f8f4a27fc497423d838229ea10dc21b14f908ee11181a0837b06f453d42398d3a289436842378666068211aca7702360efc0ad4233944e1b42118c5c7023d08be15b82b3024105760ae8a76845b1bc410f422b90522cdc4164229940628141414223922a245c08f421f906e20c4091421d864e0f9a10cc8bf0431086e07c88870433230c091421590a6215c08f40f994fa220c07c8886841b3c5c793417d82fa35ca105c17d1ae108260be8d6e840f05f46b6420582fa35aa0a7c14f1905080e0a78c808403053c63f41ff829e31f20fec14f18f505560aa8c7483f7055463941f982aa31c20fbc15518dd07c60aa8c6c82b3056462a41ef82b2314a0f1c15918a1077e0ac8c4e83a3056462641cf801631120d9c17f17e506c60bf8bf0835f05fc5f741ad82fe2fb20d5c063179905de0bb8bbc835305dc5dd417982f22eba0c0c1791759055e5cf818102ae2e420d3c1811719068e53785b280b729c402d41a194461eec4b3419d86120b4a0cdc2e105a906662c085831515063e3d089791265061e3d089790fa506166c287bd1b0d05f66b380011ad1056e0ad8a7682e72f145e3817189aa29e20accc490252312a0aacc690b9631aa0a8cc57157e31620a7cc77026631e206ccc37186a2ae4606406581b23082005c00b186230840a4800b02ca05fc618806517c62fcc602800b02fe018c61880651866306460d8c0d18022fc40c28bde82932fdc55b8bf880cb30845ea8aa917ad002e0c3806502fe2fd40b28be702fa2f4c0bb8bc302a2053c0aa815902e205240058f251e462d4a005c00b16c105260a48b6e82e305c45bc415982b22e1a0aac155172d053e0a78ba682a305cc5da406582fe0594031817702f230246058bf917e62f8c5f28bd7179e2ef45d7818f02ae05445c78b9117162dfc0328b7c831f2e7c2aa8b9a830f05fc0b28063183a307c6068183180a2fcc5f28185979a2f145528bc6830730345fb8ab117f106060c08b7b024a2df20c0c15116fd05fe5f4813117d50596031817d17a1018e0bf818102ca055c0a88ba117462e6c5c78b9117162dfc0318b7c830305e45d8417f82ee2efa0bec17d02f205cc5d9417d82ee2f020bccba900062eaa0bbcbb7024e2ee20b9c14f02ca2e920a7c155029e2e520aac15902aa2e120acc17102b22dda0b8c17102e63c8c7908b5082e7002c5af417182922db20b2c14f02ae2e4a0a7c155029e2e0a0aac15902aa2dd20acc15902ca3c8478f8b4e82cb002c5ae415982922daa0abc14f02a22e020a7c155029e2dca0aac15502ae3c7c78e8b4c82af002c5ad415582922da20a8c14f16e205440aa8f1b1e322d220aac00b16ad05460a48b64829f053c0a88f1d1e362d2a0a8c00b16b1053e5b3814994e22d8a005ca6d16a900260048af50015051e0048af3001505160048af10015050e0048aef001504d60048ae50015001e0048acf001500160028a9b000d04ce0028a99000d04c60028a97000d000e0028a95000d00060008a93000504a60008a910005049e0008a8f000504960008a8d0005048e5398a6f150d04865388a6d1509047e5378a73150504765368a71150104660058a5f0011044e51b800a82232704005410f9202002a086c8ff001504263e88006820f1f3400341058f96001a07cc7c9000d03d63e1800681e71e3c00140f18f16000a077c787000503b63c1800281d71e0400140e98bbe001a073c5dd000d03962ed800681c7176400340e18bae001a06fc5d5000d03762e9800681b7174400340d38b9e001a068c5cd000d033e2cb8002817f165400140a38b26000a050c5910005027e2808006813b13fc003409b89fa001a04cc4fb000d025e27c8006811f13dc003408b89ea001a044c4f3000d021e2788006810b13bc0034083896a000a040c4a9000d01fe252800680f7128c00340798942001a03bc49f000d01ce24e800680e3126c003406f8932001a036c467000501ae232800280d3118c001406788be000a032c45b0005018e22c800280c3001c22b800480bf001c22a800480a7001c229800480a3001c2288004809f001c2278004809b001c22680048097000c22580008083000c2248000807f000c22380008077000c2228000806f000c2218000806b000c2208000806710cc0044031879e0022016c209000100ae10380088053080c0044027824a0012012c0f50001008e0778000804303ac000401f80de000200ec0610009006e0028023000d00660028021000d005e002801f000d0056002801b000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x80410381851b21081e1fc8d9e840336846d641ff83fe08040c28d8e84030fe46ce41ff9b4236aa0fcc1f903fe06146c641ff87f2366a0fccda11b5107de0fb81f9030a362a0fcc3f91b3107de6d08da682fb05f40fb84171aad07de1fd8d6483bf082c0ef84171aa9077e1fd8d62835b08240d684171aa506b61fd8d608353081c0d484171aa106a61fd8d5e834f069c10080a918be07e20d3cc85191506060c081ff03ee077c62e4181990a32220b9c1ad07ae05cc0d48181034e0ff2234c5b114f1119e76289af1d8d03de094811501ed0bbe17282ee88cb0b9453e89ff05dd118e09384c5097d0f3647d82d6875f00041e6434b824e0eba163c129058d01d6093809300e90d264ba897706960d22152c129022e03da004c00905490c9e286832688c323ec1694281824e09e211bc325046d061e0048280800b00140c3445f855a2a9c153445d8a7e2c142a2445b94f21aec58386b8849b093453a425984b229ea22cc6b714f1115e35a8a7888ab001c3be4283850629f2229c0010f21050e0a189c2828b051451c4435800a1f4a0a3c147086911463968a7a889f1ca453d41318262140a107c001041d11364438a7c8897000c2564135826a2412224c12901ed0a2e1458a7c85130a2453e4447824e01d2017c125005d057e0af8a768283050453a413b827629d209ec13d14e904fe09f8a74888b04a42ce44438c3229d2220c61b14e910fe0a38a4e887b1cbc53d442b8d6629e20e1c1c314f507060e08a7a83c7049c25f41af8e6229ea0bcc72714f50526004843c808f011c2408a748153078c0548c3f186a15ec61b40a9885606bc6108149035e308421580a902f2304c5fd81ad07ae05cc0d4818107fa069c5c48a9f171505266068c11029205e2054cbf701522fe218dce2b063638b209cc13914e910ee512869d06e510e605d80b7023910de39e84d30a8110ce53b811502b50a1e23d828688630cc408e442f801210f21fec3fd173906be0d78c2887cb0f94775442d87ca3ba2215c1af185505ce0b98bc887af0f5c5ec442994fa1e944738882884b29e4268842394f21b8c35b42ef94fa0bbc3d2888a8843343c3738d10883f29e454583010dca1ada20cce2b118a38b220bcd4d0ee2352a20acd1d1a1e2b3468844119bae20e46ec440789da024c368440385a62abc16c43cb94fa0b841454311843e0f2c091416182c229da180c9fd13f22a2a119c8c1117a2a2a0e7c2dd06020b620d8c4eb046506ae53d81cb037d060e0cb8195023905fe187831102cb13ac2b241598b4e29e20aac12508d1054653c86bb162e1ada0a7ca79140201962d386b280c7170437086d480170544201814f02aa05dc6338159036206ac005806302ca05fc6228c35188e2fdc0c1806517f230dc28d8bc680cb2f345f2806517f230dc2a48bd680cb2fcc5ef8bf1180e30640328c2c835706ac60081cf01b230520d8c1cf01b206c460c8c2f0016311a201cc85191d05466528ca3080632440a88c92880705dc63181fb040607be6428c8c82ef07bc20181af185e05dc0d88c1a8807310c0d78c291842310461b8abb186906be0bb8c17182a060c0bcc15717f905de0ab81ab1805055e0d78403080e05dc0bc83fd02ad101e0b98bca88070f5c5ed43fd9732125c5cd43fb9ab2001c6ad43f99b2600146ca43f39cb623ec72e43ed9d7a267c75d43e59dce0db477243e39e0e051c78441b39e1e002478841b18356301c0d983d702ca2f8a0d5c1b107c605cc0d543e387ae2f7a1f0ca7914020f7e2d786b287af2f542768bd687ab30d461b858f0b12048a1e8cdd11bca379c6eb8dd91b962b846e143cf824604c409043cd844a083a1e5c79f10110f2637186e1043d0ed641d83b4878f133435e43bd8d7229e21ddc5af0d710ed64208122875f216c26484be87370d9c1c8c5050a0e047a1c7c4df0ace026c36b438d899e049c42d84d904f10e1e53c8a030d690e1674f83871d410e0e53c80db01a21ad21c0ca7d06f62cfc444437f92662ccc49a437d86ee1bcc122437b910229f21bcc6b114f10dde37b86fb043d0dd6133826502410236046812086e727a459f89f086db285453c43678ad2021c1b2c575024502be1d58394815702ac057811c86c70d141a1811c86c30e841d48a8886a7212c4288122810f15a4043856486a3220c53e434d87e20cb41f3434b8b161634545434992f625dc4ba8979024616142c38a8a868f3a7c4be8ea08667234c46c8122865729ec0f581c0864f132429e43238cf619dc54543218cf219fc545431f851e25c218eca7b0ec21a74396431b9196232409143198b5624e218bcac102bd0c563778a8a862725fc4c18a8a8617330466b43038aee15e414742fd89be1b5a17dc5c7059d0be657f856e85ef0ce41de839285e7222c53e42f186720bae1df8392837f06fc53d42e78aee19c43be42d194ee058c561815c859f289411182cd92d62cdc4b7427b84f629d2126c0cf04990b2e2e3823a859317a4163c5a50b390b061c98ae7072d0aee2a585550a890aae76781431da10a9651e8a5485432b240df429f94f60794127429d9c560ae4716429b82461e7c445429993da2cb44f942979bfa384a14ace67026a39a213fcef1052903b63db80ed12d909f613b825d12d909ae131826b04fe09f413b812284c3098477d429584c23be2139c27314f9)) (q (ReplayFast.packedGroup 6 0x387c71942fd94f2115c58984588303087c1e482fc82af139436840d982ae03640c0461b9b6e372a15bccbb0cea32f203eca7d00fa0adc1394619997605bc65e42c59c560b14716409794f229f404b84d1070d185e0f78202889b339c67743339c560ccc7164097813e025c22646158dae036c368409985e602641a846138f32114a306c18903160472304c48b105117fe2d1811e8bf729ec0e5823c8bf335d43d48d768be71e9449c45ef944e13ac0d880db0dad17b647d848b0455173626b84e709b6391c27782090b99177e36f85de8bcf2bec40345618dc215822f2c4cb023d178e222811e8bc3038c1de45df8dca2a2a2eece231c6d176e53d81eb0379176602b81928baf01e40378566849f079c12745d5843e048c3d7882e8ba70b9416a45d18f4220122e7c5a7023d17362798e7b0b863a1c2e4ce971d4d171618784028b870ff41f98261094607bc13f8202810301dc04085668b7f1b8c09141318dc604c22deccef1a0516de4018b2f100916d61df83928b671b8c36b45b18b5210aa271c6e309c61b5a2cfc4c703c5167649780e3126d0a6e236815480ff200403f8808843729f410d821909a20a6a2cdc4770aea150a2ccc3a70729165e2b984e10ad5165653e87a514260d422c9c47b133a20021dbc3b707391646472847b0b19163e2ba82468b1b134c3a7853c8b170f141c945898856025c1de45858ae613342a0458389b214a20d2c3ab14ea16bc4d08934833f067c0d2815a8b031fc43f489368aff02b4058811c8afb26bc1cb4563944a14641e4821f0ac3170436c455f831a07122aec4ed012215922adc9af072d13ee10f86ed09f515560bc8b2108a1153e23881548a9b1e5c3d584528a931d6c3b382908a73021c2b4808109b114de1788a768a6b17ac2f4811e8a6711cc0aa4531822e1122297c089013615aa163c5e9058d14b626785730a8114ae091821f0f6220ba294c937126a1e842d681228a4f24d4082892e8a4716b422b45219212242c08f451f8f36114a28eca7d09a2116404f844c8a370e941ca451989be1b8c36d8b1d0dad071605981c481ef062407b44d992f225ec091446389b2118a18bca77062e0572218c32f0861064e01c80b1005d06460c981910239083e109820e8a23059c0b5822e86830454224433f86820cfc08e42db817a0c2416d450587e20f9a281c7f90ff624ba0e2c1e503960712280c51303c50bd617a88e714f913fe4878911023d13f63458a7889f70914374821e81e7243c3da845281df03cc077896689cf38dc71c829d1c3e380470544a99d023a52250ce811d21081e73b8e53040d127e7178e40893b381c710449b9c0e386a24ccddd1be106160c28dc6892b36cc6e343fb9b6637321fcc3fb07f1124e68a8d2a891f3454698448d87da33fa244cceb19fd12166758d0485cf0b9c66b41d183a232ca240cc971965105e0e88cac840b325c65641f783ee128471841f78352127c70e41a98352127470441a98352126c6f941a9835212646ef41a9830a105c6e44185830a06a40fb82051af906160c28db4835312040d484951a85120624084931a591206213848f1a2d109e1f6848d1a010fb61f6848919d90fb6173848519b10f3e00087b7105e1fac3c842e783fa120466141fd83a207f465741d183e2074464c42678e9a001c173426584ce20fc4228265079d09e642f84c7024e1a5c273827885f700fc01b82fa859304a448886a505910f96522868287c7290c2da43b3884e0eca0ecc42703b1055e0ab84a88303055c612818107da30f20f8c15703e20f8c61342ab85560f92252c2ab09490ff61fe84a489f33a7475644f79d363ab227ace9d1d5513ce74d8eaa89e339f474644ef9cfa3a2a26dce4b0415135e7148e3c89ab389c71e44c59c5238ea261ce271c7512fe6fe8e14897b374c6f444bb9baa37a225ccdd51bd512de1008dbe82fb34dc0be44b59a7205f2259cd0d1a4112c66858d20895f343469144ad99c233da005c00b199d12ae0058ccc895330940f841578952055c5ff44a997f6304a0d9ceff0365080e77e81b283f73bfc78141ef9dfa3c0a054c0a9196d069e0548cb4801702a40058cb882ef069c64d40a9895207bc10181fb015205dc63244a9834e3282253c1a7193906ce78081b284c33bcc13043e59dc60f92252cee107c910b676f842c89473b7421642ab9d720aaa1feceb705550fce75983fc87af3ac41eb420b9cb2082a104ce5704110a5672a829507e6398214ac2951cd9128670c849f9c0a12766f7849b9bb612666e28417830a36c2100cd83040107fe6c081fe83f335fc0fc43f99af607da0c2c205082e0fe46bc81851b110fe61fc8d96882f36846d2417d9a9205f20efcd4703bd06b66a281ac87f735040d44205892a08141fd8d3f082e353a1fdc3fb1ab9125669484939a26123e67e848d99d2122666a8485997e120665581fd83a232520f8cc3b030107461f6848103fa07c462d8c3903a112066428c8687db308c1f1cbfb181d05ce5c58172841b2e240b941b3841a06cc1f18f0c836706cc78a420d841a0fb41f18f0a87db06cc78942ab85563b341f68ec285570aac76b43fd87fa3b2c1f68ec087fb0aac76a43d787ae3b241f68ebe87af0aac769420b84160fcc732420b852a39c2104c20907e6398a104c2951cdd081e10383f31cbd081e14a8e6a8403) (q (ReplayFast.packedGroup 6 0x388c74b8e370eb21c6a387c3050e1d0a8653d80b3039629ec150823c849f093c53d4783946210344b344199c6638d420c8e1709351c3e17082d88b271e6c2c946db8166196a33fc9ff09b21a8c38785ab0cfd158e19d833d0ea1152647a8562896729ec0df8ab3038512be25984af1a1e34446838acd19f514e6500892e89e329e45008588811f14fc047853c89df152429c432389160c8a105c20b09e107e610584ee835b06b40fc41a7834e3322054c0a9199513c636d84f0852b1b6c7444201852a38bc72241ff83fe17e41008dc08edb07fc6de46df83fe36ea14ac2950dbd082672482088ea303043a847558eaa29e21bcc04f06f1147628e8a788c2723943b642698faa184a016c02d04d20ab2291c52314f11e0639e875504790e26284875b0aee15a20d2c3a5034903ce42e80f286531a442658500844f0ca4113820e86eb20fc1ba884502650e1674f8ea1070a0e22393c72714f514c619e85308aab155453d4481894e12023bfc7710ec207023bec0bd05ad1dee50189ee8ef30cec19e811c8eef1a4c4f5477581860b523b6c4d30ed91dce23b88068edb1e94509888c8ed7168c215476990aa288c315476594f2134c3a783e08ebf0e941ca47599c8e08223abc057005d1d46061811c86f313642d68930866f169c2224335866a0cdc08e40b994f20de421540b5816a02e408e44db89b613ba3a6ce330e8b1b7c72182948e83150457b85428e731d8439946838d060fca39bcdd715c2376224fc49f040d1cc653d87590e721142397c68909d2167a1bccb2506f11cb667d84211a06346233dca7508f619ea395ca010d450e7e1d1839e882b347c20a8cfb1a051ca6209834c8e4f070c55681bc8e3f0474055802e87130e24544471d94ea072c09d40918122111a38dc6db1d0d1c6639f899b087d040653c80fd020229d439d842a81ff03f407f89308e2f1d843684713812a0aa2387c9ff120e1c0a384c73d09a614f2381c931162a24da37fc69d144a27d237ec8d909b21bee00182bf02411be6501842a8def28044fa416194ee057c55081608ca7047c27f86528de71bcc53c46f5920e288c4fa46f38d260f82378c4111bc1041e404807f020e048a31aca7b016618d2377c8eb05b10d962b98364804f04e4013813a8ddb15a4584856c8dd3142c2a0465f8a2a17ac2488532826704cc091465d91c223a454545c38f52199c229446788ce3a6427c86830b851736233865d0cbe379c6fc8de10b991b9e23385c289b7197426d42078cbe197410343d788ce0f5a14ac65d0529129e10684a687f317e41fc41f98bf207e20ffc5f903fd12de2fc84b6834f08340d34177841a05da0e8c173041a0742054c20d015106a60b985f9041a06a470d418582e608342fc8184891b08340b9848c884f08340b98426882f05cc106841685cf08340b982e683fb08340b981fc83e308340b981f081b308340b980d887db08340b983ed1a0912b600584ac87fb119c1fe42ab88ce0aaa252c46709490fce23383f289e3197c27844ef8cbe13ba104c65d0411082e32e8e4d04151b7e32f8e788db7197c73d46d38a1a143c08f46cf91d210fa364ca7d042e0b8414146c594fa047c35b879906a11b0e18282d28d7f1b8c0a846bb824613643d8896c8d7326bc1c946138f6e184a35bc85910b6047a08bc3bf022e056a35aca250c5727fc315427394fa08bc13942659bae09946ec46b385ca0b5a358ca7d05ca09ca2bdcc370af630d2357cbf70a162fe2356ca7d1c060a7430e46a789b2241c16646a594f61a7453d831d0ec22c8439346a3920e136449a46a194f61a360f281c28d070d1c753467f8f46048a33dc74f08810e3e74f838f1d4119e60b9820d05ce32a233bc3ab0cdf0e5457583968cdb29dc0f2866b82360582334c6d3164a1b420abc7610d36055a333c7d50fae047a332c68d14f1198e37184df0da9196e17482d489571cec53c400b841a12ac3318ca70cc2196c0054663834e002a330c6191921197e739890d1ce9083662b846918b105ce0b9847f0419197672888eb1c9d196e0bb80a8814b29ec05281eb0bf5196605985d2871f26544c98122810b29e437182fd010a1b5a118c4df071e1b4424882308caf13b427582a68cab1e4c3d684528ca71e6c4974651807200ba038c56b00e21592327ca790b5a115c07489308c9b15d423b859b0c972c0c29f45b389be16ca324c5770af22a2a323c57309be15ba31ec17109a609ca291c63d1606148a322c12309160d9a321c57309be15aa2f6c30511f6087c2f6852a8c830efc1ce428189ca0a0231fc74f08f6090a291ca790dc2148a31eca790dc216b41de463b8aee1d2c2a246398e961d4c12240e18856038422c45b194f21d3c2d846378916158a316c03d005d158e275825487ff29ec059862d0ac6189453b432391f20664478832308950fa61ff83e907cd158e53d85628c5b29ec059862d15920b5406b823c8c6b29ec0e5823c8c670e9c1ca4631860a100a2e8c21f0ba2048a2e6cdf51c22388c2e6462f843e048c3d088088c5b158c53d462b920e27b22b1ca7901660b5417482f505ca29f41ca87a5133e158c4044629944a15822f3c5e71011189e20783e6873f0e7c544462594f607940de4623811e02142b346219d263a8a0bdccbb02f632f230fca790dc6134417e43f787ee051a30ece0b0793) (ReplayFast.packedGroup 6 0x1e603c853c8e97134c2bb874b0bfd22fe6498a7514ee32a430c88be91bb29ec05581aa8de31bc444248db9b96230a161ce2b1c5a0af615e82c3151108866e184110441235621c8874919b34cc40a48cb861202f416948c99d3e25f475048c78d0a1cf422848c5998a2202461cde111091c76022871c9183066426c48bf840a0c2a45ece0b1c3d090e4728242911b027444648bb8e363a8c74b83d71d4e0fcc2fc48b9861633c245bc20b0e8a07da45ac30b09110236117808c826738ac71682c5026522ce18480bd05a521be26f886e916310b413f425784ae36ba453cdb91b9504ce46c8132914712241fc487b9bc2221470545cd93fe21ea154c4d912d908866e585cc811b0ab41548221011906b669781ac8dcf3034610857b0919050623481408b9313cc38d85c90dcd090e10f8242914311dc40147bf8f4a27fc04c4611814e196a20cce0d1c3e10643088e3283a7074c09d43378b8e0cda1bbc45908ae1d543df422d86ee08b21d7c3af0239125624a84988eef280c3bb43df94f2284c1ef4029837a00a40df45b194f21d3c2d8851d8a3a048a44fc8f509d615aa0f3c1e7017a06f223ac4750aea1172449c8871125225e14b8896913b02f443a45db94f602f42ed437b8f4a0dea274c69b09d1226e3b88726913316bc05c424f817a093a44bc4c309b5222e58e888a9127222c444407980f215023c3ca7909a6053a032c4d314260192316c8eb05a900f601e862d029a04f2274c4e90f0d224647d83091111165626985948193032c06445f9855610b42fc42bf858a048471582bf1c59223e24b81629117014402f883e9113190c32246fb80a21912064c0c902710cce7158e2d058a1bec1994887809e014c41f487b8f4a0d423d1c75503851e7602780530b5a1a8a23ec7a308f9114e3ce87b708a521be02f805306ca15bc57f864290a72c2c2b7483f89b225c416687b10b82048a2dbc5c10599090e2db8477062103d64728a7909a6090c23b80e110c6219c3cf87a701ea22323a0c8e50d8911fe3a0854308fe04e2357c4910dd91a5e43d81228d2b1a5434b86c483b71abc53d41c794f6071c0ed81c28f7f11a409f47a790562bfc41746af838e07740e146898922153a140c6890501185e41f8122847b077411e4173893e05cc308c29d1c0117e6130827f0c2d13e63a7858d0c2210aa251ce8f1d261efa106c4a304fd081e2248750830b214c3578c0d184215ec0c241f790de13e20b9cded0d5e214c3d382070bf205cc10681f71c8105f66f6886f02f9119e43784668b9b37b443785cc8cf3214c35786788dcf21bc37344999bda126225fcded097d0a5e6f6829683a31abc0e841a99bda1abc42987a70351123635788530919109e3578853084d105e357841685cf1abc42982e681b31abc06c430b90a60c2a1f6c8530d5e0fb2256c8530959002e429800b19c233e2130c86f04c109fe437827e910b37b46fa488390a63372440c85319b521fe6f68df890fb239423f853c8b2b23942ca487b8f6214ac57f882a86fb1d841b282f985f215aa122c7bb12e108b61be822d048921e628483650a8d1b8616a8ab505b116fe37085be90ef10e4169487586120b4a439c50911ea165c32241c58c1a0712438c5a70a71120e241829a891f123c0d6435986b20d7414147378e6e370a437ceed14623bba434cd090829219e53c8831106e087c432c4cd10c70d042ffc54115f215122f0c0e90bc1091e35584370a7a01e4123446f88de17fa1a0c42b048e116207ec0fd0681218653e879f1071214e668866519a521461d58394909f10c41ca44938e363a5a23ec979126d0fe624983f8809311f40248a74909b126c24f484b92f21c0a424c8af0ac9211e53d81e7017a06f2422c4691261210e4cf839690830cc421c483d91d60b620fec6af184215ec0fe41f18d5e07c23e1ccf11a061f0a41dc6df1b9d20e653e88e509a60dea414c0a705ad0a8e08e809305451a463478691023d07c62bd81f0867f0eac1cb42a5867e0a9240fc96d167225ba40eca75007204e2099c2bf11a604ca40dc047008a201a40bc469017120360d68d191a5d0dd66eb83751bb11e16356874483bf29f4269880c835b1e9c0d6417d8f4e12bc684817d1a3a12dc69984bd03be0a5c36f84c31b9e136c6f284f31bf21e1437343f98f4e0fe240ac7a703bd12d63d384b4901f1e9c0be41858f4e0612406ca7d14060d42405c9f70c9104ce09981208feb05c40f1869714f11fb606282d489f33a3c14a8e9709f21b9c1a38ea6866b29e426983348fd729ec0f281bc805f02ec02a802e8fd30fbc0a347dd8a4e03a409147d9892e056a3e9c47b14e91f46501885513d91f3e1e282c0889b347420a842108991f365008a788f970eac1ca47c994f61a8455686248f8f32ec33e8cbc8f8b375c4228dd88f87346c67284888f83259c5a189688f7f0d1c75147b98eaa1dc40e147b58d2a1a5c08f43539bae0d4c6ec44458b8e11123d6ca7703ca08d23d5c09506120a8a3d3cd3d0eaa34ea054c0a9195232c23ccca79140210aa3cac50f0a9d178e27f85e28f2729e43498a0309a611a439e842a8f2316bc3d2878f925a2d0c497478d8922047a3c5c931166224d23c4c5130a2a047a0b6c16d02d22a223c3c4c903c51dae47d82d8866b29e4501874f0d2a1daa0c1c183066a11223c2ce0f1d4e)))) (q (q (ReplayFast.packedGroup 6 0x3b6448d86951106388c26b84e70eb2082c279839b10a220a44a9439b90aa385c45b426592760e6a0c2cd2714ea186464981771962231467d80a919ea341c22688cd0f8606b43b6800b095e07fc6e18dcf097207ec6dc83d1097e108471f8a7b0a1a0eac45981850f8a099224ccdaf082236dc6f284bf04410e6e53b83bf1d5e215442c89071c2e0bf424c8ed914ee0efc2108e3f068e29d430c8c9302ee32a465888c519f602a467a8d07089a002c2578d27119a07fc1e28dc31d1e29ec6728cef0e5a06b43b68dcf097225546938a7514ee18646498177195232c44628cfb015233d4683844d119a3394677872d035a1db400584af03fe0f146e18dcf09720efc48382fd0c52289471f83471d1e29ec0f58c210a3223f406c8617091622fc6f281fb097e36e46e588c31106388c26b84e70eb2082c27988b71052214423083dd09a60e6c0df8755029d255631a8c0d03e222fc0fd8db912360f446e58695097e220c71184d709ce1d6410584f3116e20a44a98850893321541df8629144a32a41e28a750c32324c24c8635181a07c445f842114f622cc0c287c511f9254e1ee81bc916f0d1c7478eaf1b5e125420c8745052a3a5c75383f3055607bc45883d71d463a4c7418e7f074e0cb41ca450d9c2e36bc45b83fb0a1a135224cc42114ea18646498ca9078a0efc53d81eb1842146406c8617117e06160bb8cb1118a33ec0548cf51a0e113400584af1a4e23340ff8dc3097a1f0c0d6876d1b9e379425f8e171c7e29ec67281fb1b72372c46188831c46135c27388b70eb21b6c1058185093207da45bcdaf07f6125444184191c46139c45b471d8e3a29d249dc06b0d6a1a2c53c4599865a166224acdc308221252494c8e508e2098a490ccef0e59246e0c288b2909f1a744f648178d161f42309c309014e0b5a229c65b015a02c4427438d865e0e520fdccfb03f5077e47281de81eb248453c40d594f2035440b406b94ee01ac1c6407191ea01c2035c3bf078a0e2c4d7806b14f20d141a1857f0ba61652035ca79121a0bf430984d3065a284c3d2837904d20d141a180f514f61d4448d83dd127606fc494892b0eaa01aa1c6ca79142629d44728395133e0e9c485847708e2114c02089070f6a0e342c1445394261e9438b845292a3142c3aa85fe88a7114c29047178faa1f5c29042a78f7a13b415340f591ca09a453c85090e7a193438b87090a5a160c3f180f4928f199c2f6456589ca159249ec73d02a11eae3de87bb0f551c4e1848712820f026408382f292771a2c26988e50dc6109404e83870eaa11a40df850b08fd24ae10f852b091608aa14fca7b0ea20a7a494c1bf0eaa0d942ff4925932e25d449b420988320822491c76d1b9d2486269873d01c10ebe1b183ae923f267c1d583a7126e24bc0718106800f001c54545c9852e22042e4471388261c4a290c11f0a42169c497488b890a117a40bc0d709a61cf440b81388d7b1a142df86bc9053030406183630f951a1e51282fd0ec2221c444424594460912035c4d300d61ed40a783908407220c20c868683df07bc10142fd911620a2132c5bf04ca059c17e491d8ee221ca48dc75108c1246639681ac922f239423887088d1f1fb4326406594f21a3c39e806491470364102487f9b9e1a366f2888089430b84370426d8d1a29ea0fdca7919ca108445141b39d0a3a4c75483f3055607ec0d988b107ae3a8c752826d1cfe1282344cdaf07f514364418e2289331d1424c841889d3389471b43fb87f61044461427f9d4609fa0c1c50d09d100f618282d2802700f453a4011802600440c142a5832a004415244b58fae141c34441ff896a07fa407c80f03fd12de25a84b684c3203c25b41fb84c207ea0f7c26103dd12fe43f84be910721fc708488190fe383a0d3c1a7110502a60548882902b34d440a45b1998e22021bbc0f90b61091e354824685fb0bf41bb48c7918e29ea2e6c5cd14f9114e48484528f7f1efc53e490b8756267c3d2826286f3014c1bc45c38082012c2e14699864a0e9c32041d78eaa075a32bc65714f50cde48583368503131c14045958b2a29f232fc7d70cbd045e08b8a76858f1a6448585c7058d016e24b805a834711a40d1441988321ab240fc5c70b751c5e472870908e21a422ddc4eb0e2d063e2dd812309b2063c050881e8b7725ec2dd881e92270d2426c84cf0bfd243e3b08872920b1a14399448f9a32123a429c9290855190e189897080e313ac51786430ad601c426c881f12e217043d9836480cf019c08f436786ca214c1b345c98986388c26d8e370eb23a3c73f83470b91240e10c861286170c2c24249018f6a1f4245bc759116d17e61f983d70bf122161f9827e87930f24104413f827e2a7409e46959bc6221232bc5090ec2231a28ec46908ad117e2108d18885b29e407c869501c21472156c3650722150a12ac45f055a195c47d825484ff0aac1eb8261085a07ec13f81b28653139419448ff8f3e20c440348fd8a321584091438394f2280c1c1896f01c603a41c348f7860a0b4a324cb0900c512ce32485fe865729ec19584b3032a02d23c1c7bd0f051ba60de87550dd123b64bc87b112e120a6030805100be1aea0e9c309105105a60b481d291770a5474b46879c461d1426b84e71d06136c3ac8e9309e622ea19bc687066d185e6eb8dd90f8a185a46fc48b0dd9) (q (ReplayFast.packedGroup 6 0x370c3b68202838b0cec175413d91ca1e9437589df038a142409e41c593aa277400686eb14ee28f451d82f10a12239453a8327133e242c23e847703890c9e2be88e511da08840e242bf906e1dca0e2c7a512261a9c09180d781a224c2006c00d01ae3b6209ec4cf111a150206bc9df14ea0e9c196839900d5012617d811e801b29d453b87cf074e13743758b2d147a28ec483800d0f2623942be83950a12035c2968221122601243d287e50fce24e419386670142168435d40498f0e07144728a75074e01243fb87fd08e204f43d386b702de1edc4ab8143023e0c0c2648540838b1c2453c40d7801a29d41d38395165a14243758a3d1476035c53a8a77074e15f453c87d71676239453a8793120e1e941d384d30e1210dc43e87e3069204f449c816f0b4e050c35b830312ad035e0068b2d0dd6142447287a514f203d443384d310a62022006ca770dd62cb451e8a3b12b200346928a7503960e9c1c6839505820d5440e81c50171003653a83a714ee114c6d7838d001a1b7c70b82bf14ee1f3c53a83a714ee18646498177195232c44628a790f8a22fc06c8c210f26134c07a8459045a0f44023813901ae074a1e8c50911ca21e42a387b10aa615442be8826857f13743e784111b8638fc7578c9302ee02a40058619195232c44628cf5095e06b44078db7097a0f446e584bf1186220c71184d709ce1d6410581f70e8a29d41d3838d072a0d54198813f07ee059c0b58e01057e18724acca75074e2154511895707291cb6028847710f1003653a8a77192605dc0548619195232c44628cf514f233946778d09082a233440a8d250f8a1cb445f81c501b200340078039005e308209fc13f14e9255e486832d13d91bae5018a78805f0474017432791ca0c9a28fc6eb09f5137619283bf073112566d7849483c713740f1417b8f6e147a090ccbb197a29dc0bd812087ef15fc17282d4875b0eb41fb46dd944a137c36e495594f2280422b444591ca11ec29d442f91d61b82205c22308890c36186840b085d245e3b88916920b1d844824877868a21da4a9c57f05a90f7e26583de92770adc3e38122886707cc219421b9406086a3c8ca13133a1e42392c69314061c92488c569010e222a2b3c56d1622159a3bdc8e508f6098a0bac74302e9113e4ce85a5122208fa0bac6d3089d04860ba812082171a4c3bd40fb8e86142412c401181f6042c008491b8d0a1d840d749178b96056a460c661118922de75783f2810302043ff488b92ea25dc460487f942614820b2c76102c921de1e28392903f0c3c43b443d8d261cec21e431989b20c623e2cce519de222c53c47c3922a09a2392c9ef168e27aa21ec44f162210f2036c06d01461ada390c907087518ae68c88148b731b8c1e3450f92e22c744b64499945e207a16fc6df10fd080e6e78202848f16e42d085e28463013c2d686bc844311dc2ba853e8407385c24c41fb8a1e245a0ccc7611111035616f82ff05ad02e64d7818514f21a14110806b14ea275c4f18b3f10b6216406a83a7133e11f43ce87a501721c5c20188fb0612080c2f640d5844201ac42c8b3f13c629dc1df89af030a0354110832d0729035617e80b91d5e29d459f850d1b5e066406a81d283330efc59f89e30f4a24944eb83c5135e221c17e83471cfe29e46728a750c32324c3e18481118a33bc396885b0d0a3a3c3b0851911fa122c0fd80b305a611842f681870cce1c5c17d8337133625dc390819884071d8411840b994f21a14032873d09a623943698459048e02e20fdca79084233ec6498177015233946798d071a3a002c258881503fe370c20884bd0dbe373c6f284bf10aa385c71f8d25035a22fc6db81fb07f61254101450d90a2196c1a183450afd088653c842119f6324c0bb80a919ca33cc6838d1d001612c41108daf096e26bc0c28ed914ea29dc30c83bf078a3a3c6e184111d5e12f471f862b10aa385c286862b14ee0efc4d7818510b6289453c8a030d3a241c21d87230e1a1c9419b84250d6e199c3a5883e8a1b349446686df1b9e1f1453c842119f6324c0bb80a919ca33cc6838d1d001612c46d784b71b86104425e8d25119a1b7c6e78de5097e215471f8a031d5e3b6453a8619074e1f0c24088c519de1cb40d68db70a1a07ec45f47c59cfe0d1c24c81ad0e5a33bc4628cb119511d2e243829a8c5726bc0c2869d144a18aa110ca791926339450189af030a1a7476c8a7514ee18641df83c507563a3c5128eaf1c7e241c21d87d113da28f451d885b044229e4229850901ea1cf4269874b0bfe15e41b287b10c85088673f8347110e1f0c24088c519de1cb43e28a79084233ec6498177015233946798d071a3a002c258881503fe1c8c11047c5866e1adc45b84030cce1f142f648b78a12245a3e2c7610b65088645f8d2503f606b46dc876d04411f0e06c81f11842303406a81d28d2b2cf441c46179bca12fa2fdc6e703510e6e285886e83530fe42108a7882e706a40b9422187a2374425c84bf1c2e08820ccc1990dd9099653d80b30bf5061653c868b127629e453b83bf14ea32a41e282650ee218d460681f1117e1dc46938a750c32324c0bb8cb1118a33ec0548cf51a0e113446687c3035a1db400584af03fe370c6e784b903f636e41e884bf1b9618d4509852319ca134c2108e3f068e3a3c7578a7b10aa241c70b82fd030a) (ReplayFast.packedGroup 6 0x1d84203401f868a0d0c2bf832d07ba24342058a75035613bc169801f07ba0d141a1857f01ae0cb4486840b14ea06ac16a82f505ca17340b8844709da1e944ff809905de247c09389e113aa024c47d80070e020e5c11c8615060a26bc2e3807b079e047a277c9ff0dfd007e1ee8345068615fc06b832d121a102c53a81ab05aa0bd417285cd02e2111c27687a513fe0264177891f003e13bc4f089d50126001c3808707072e26bc385861511f60c143a5852a89df0f741a283430afe06ac4ff890d0dfd102e3c88a7881af0d141a1857f08160d141a1811d024a15fc19687a513fe0ce41ee890d10b6279c35b863110b2275c0ce82d505a6113c32d82f511f629d432881ab092e08ac06b87f302b224ba06bc44f14ea194424b822b106604943d289ff1002242c4cd857d02b2035c12081870f16087c148894b09de1d6c2f186230e0a133a205c2d505d20bd43d2854105ca0bd419687a513fe026428f832d05ea0b943d289ff01320d141a1890d14ea102c53b4541900e0cb417a82e50f4a27fc04c890d14f20de410f451f933a11e433f440b823a15fc328849705d20bd43d285d908c201fc3f9822a84bf23ec12f824087631d5439e81be834f069c65d80a902ee324c6488ac519790c4653b8a7502de1a02173c99f076101fe03f831080f70ba403d4037806e102a0b4c2e702d112ae027872c82eb05d453d423180c208c2226c4ab0a89041e1d381068233046428f417b921205ea21ec43d14f50046007801081f703ec53d41df83be29f20d9c1b308990f364f88b4113d506164d78184854b21643e1418390ae060a00dc00f0549005e47583cc802b005c00a81208033006c00c812088ff15043aa847e898329ec306862483c713040f140d792f6035c4b74793920e28042c1478d935e0e4a3b9c32f0a351c764fd880a8df320dc22544e180be1382033c0cf00cd05b617182dd02d91bde3f9821f0fe2023a379c5ab0d4513861b2812309c215b2375c693140227c235dc5630c8114c653c8a010a45108e2118a7885a3030406187510862083a0daca77022e06d4298405594ea168c33d402f94ee04740178055025a0b4232ec64d0245187657c88048847133421145ef8ede1d7432e45e58f520a2229fc73d0a7e150423b84cd09b1175e53a83ab0e39173e2d78a010a4d17163498a0113d916861d2832d072915a6512884e8a8b05c437945398b5e280449a43df87be29e2108ca7d04220a22296c99f0729117622e85450a7e05c447582828a1b0d0c1a283dd11b905a60b481ac89af1a4c37b44cf8df229e2231c46314f113262d7853888c71a4c39d83e088bf1d84334444d9d1e3a1474984a31d522212219c5890bc2048a20aca77078a01642194269921a0d8c49781250b9d08ce3aa81cb0a7902ae53d80ab0465091e6778d09089908ce53d81cb0381080e53c874f1131075628582d2803f007c1694193806e091a0b4c1f1094e32c44628cf107da117c53c4147867a0cec2bf413d82d229d2083c99f047d038e1d3838c81031d842f7407b91ce0b94083400d877e0ce41cc4007827a00343758b2d147a28ec53b8a7500f618c404089dd13aa277c00383a905da07541ca83d3028d020609e840314ee003409e807b0c62038c53a82eb10a23a3c76c8c930c3232a41848c2101b222fc6e184111b5e05dc054800b1962231467a84af19e2342420a84b7097a0d1c3d28e7f1c7e3abc59687c5102a080c0d680811a4a1c8c119400794ea100c18488fb05e209a428687a5000e064c201830911f609a43d28517016602c40568363072a267c49789370ec209640518465010e118c3c641938ba60b544738429013211b44cf8397072a15f41ec82a712620b3423480d1014204fc2f68667029a049c0c98362854f25ec26c888b043e122c2b382a7104d11b63d2892f126e098c26c846d064e29e2003ca7507a2100c18387a5124a001c17782d5016202b41b1839300d5119626c888b091615a2003c8cf057a235c00343d187720e841cb40e3921a2cb4375800d027a18c43d28a7701c60efc1cb899f126e25244a1894d13da216442d840311f60904248852114f1038e006890d1db22cb409e807b0c623abc35a840301c634943918232864f169c2f24233896a08663c386b681c729d453b8619192605dc6548cb1118a0c2461080d9117e39fc07187c50359038e1848dc30822324c0bb80a914ea29dc30c8ca91962231467a8c2101b222fc6788d09082a002c25788cd03fe12f447d8e8f068e38fc10183ab0cb615f428b8686810306b4692865903be29e203dc13d001a1bac53a8a77165a28f451d807b078a176419f85c501021da203dc855027a00343758a77165a28f451d876913ba275417887bb0432215413487a5124a29d44cf892f126e11f407187bb10aa23d403d86b90f820904050848b09221e24193811e84330e542be8343068a1f0412289530806037423288fb0432122c1204081878a0e4c48687a5072e267c49b892f01c6215443b836306860f742bf85d312a6100c49288e708ca10a447d8233043205c43ad844709da175c040432788c6048a03dc0e310aa1e941a1834512a6239c172846512161efc1a882190466222c03d875b08aa1aac53c413d8a122cb409e83270d690c46497893701c60c42193cb2d064e11c43c386b6864f23943848a788407))) (q (ReplayFast.packedGroup 6 0x10de3a18a790d2216bc263842a883f145c05e85b506da1ae21e5c97907950f363c98573024d0f2e4bd888886db241c3434239891608e2021c04302d604ea093c73d0439034628b836d144e034405e81b9081a125c53b876109d6049c1df815a877b1e840454321888e29d2068c907077a0c84513836d0372145c05e85bb0b9603443d9850f060610321dec97901a101de03b882e86430c84068c0d1017a243a190ca270f5e017c02881b90a2e02f42068497046a1a9c483897906410e2e48388ec86db1a1453c42778ec213ac30a40d18f9a034413b8a770b690d6e53a847b08850346010827712f6014c0278a23120e1a9c12280d105ea1a8a1abca790d260ef20b7c16f0cea29d2190c9710b960c0a13bc27714f10c4e2bc88ef0ad50c0e24b89af02b509f649b8b17126509de349890d0042145c06180c1017a158c1b18a0114460f344f68715147628f413e85730aea0aec1cb89af04ed09f601080bd0ac602cc0dc851704fa288c500873d121a0c0c1c5899f0f3a0c4c4bc88728627267c49b896b0b961e843ec836686070e5c2ff89af099a09da15dc99f0b0509f645588a50ad509de47a8465048909c66f285c884cf15d423b845c811b0c140464251860610da010c021065e0cc43a8421d899a17fa0abc9af0731050e2668122820329d429a899d0b5e19ea076c3f10439037e10b83ca81af0c1437740218042162c53b4021804229e202ac7b704fa09c2010c63314ea1d7c32f80b308f61d0c16089af0a5a145c53b85b500aa03b4296863300aa29d4349809308f61d0c470802101be16a413d87110886099c3398301077900861288711016623a447080d7037618cc53a869314ee024c23d8743058226bc29683950372145c41e88fb0286055c234835700420d6c221845d0a4a0d9408087b113f20904190888e82af1a4c0ab4143816623a447088eb01261a4c23d874314fa145c3a882d10002084c29a84c70bfe18ec2b98365051a087c189828b06da10ac0a1841e84a318cc53a82bb0e86145c48240ed84a2098c22f84c704ee0974076811e80ab29d42f48054828717f40a142bb8ebe18cc53a80b308f61d0c29685170e46037c53c805508be29dc2da87230a5a18cc53c805514ea113c32f81bb01ae0b044d78a7d165a1d0c23d80df088211a438a8a3d1476145c41e88e111f6055c059875105a200043de811f0482131c15d85ff0c76167c1b289d313b6190a22fc65f08f61d0c2c282510442131c138811e82af112407b85cb144a14640ab8946889f162c53b444788f6110206bc0b30c6629d406b8a7881b7034406d44459662200a06dc0db077910fe1928398885323ec16b440d91ea0592205ca75103620244cf8138843b103410e40898db2022436844078e9e134c2d784fd0f310f06218851a861b16443a784d3161e11120f4c1e907820c321ecc45f113619a20c0c5190ac2060434b43d18d3a1ce21e7c18d14f23394490414594261b94468898f02890ee653c8a0309a611621c3c937133e0e5a17ac99f135e0e62116c4cd0459085610a8902845b29e40a8822d141e266c36742ef933e0032176c99d09910af65988806854f0e9c26e426987720f0c5444239906e08aa0d5c103073226bc4b34187906e18220aac48702a905663798122829b06f43b885488293087c26c813f8b8225ca09ec745053a38ca093c5cb02361b4208eca750a6a1102086c8e5141a266c3a3843e82070efc19c839881af14242c840cd883a0a8a04ec33d0725024e4d580928133131c2ff409391f2061a048ca77077e19aa045c61d1011021e183814880ff29d40818167027d01ee35b877680eb1f5c2a7403988f61d0c2a3401f80ea007c1a283430afe0cb43d289ff07ba174c4a982f505d210a404c81710072049c043866714ea06ac34f8a2500f500e603a8345068615fc2e9832d0f4a27fc4a982f501320b4c47d842905d201fc486811d007218c4152808714ea194424b808b12620c9c53c408b928a24fc12040878f4a022a01cc075068a0d0c2bf85d3065a1e944ff895305ea0264174808b121a0cb44ff87a500ea0d141a1857f0ba6254c17a8099054a047416988fb08520ba4043807f07ba29d40d5803904b627fc4fa8a3b147a0a943d2800708da1d543858701133e04e423288448117267428f8262810f0d141a1857f10e901fe03a87d7003d01d61a283430afe0cb43d289ff07ba24344f389d70cb6021c092836300ea05c42e9864f00fe2352043c9e7068a0d0c2bf832d0f4a24344ff892507ba1adc2278a750356024c08e803901ae0b54169865116760bd447d808710b2216c19687a513fe267c1348a78810f15f40ac80cd030e24bc3c587551336116c2788a79029e222c435813c80ff0f741968a790f2229d40d581710c621f5c3d289ff121a124428a8461045620cc10f807f010e0e043ad87670b02238c148407f813a022c2b340758f4a27fc4928091029a124403a844709da1f5c3d281ab0ec2145436b855d0ade005c47c810d013601fc4cd85df14f1053653a879114f104f609a85de819b04ec1cb814d14ed024e42a8631065a0f741a283430afe1adc2278a750356275c4f387a513fe0f6448682d3033a0b542e988fb060e0bd4176807b02e203340a7838114f21cfc2d38a77020e1e2c1c383d1027a15f404f82bd030e0a9a03dc4470b8e) (q (ReplayFast.packedGroup 6 0x90a0acc99d144a1e9c418883f01da056234fc2bb02ad06f63b8876103791a6e3b0850914ee0d140bd89e701e203ac4e88a25122a1edc3d388310d360efc177861d14f21e4c49b85bf129e1b7234dc761112517be1a282f10d72224a077c345001e03c407589d113be289448a87b7000214b417886b9072a03bc2878887107e23b42e5897512ee1a6c26480c5112217bc2c9469b94ea0e9c53c892f08d2112431cc191032a183453d44c994f6142435240af82f601a453e80eb14ee24540cd84a105c20b6447d8639068a02bc29684c914e918e600087510c7229ea34bc423107d16863d18422899316842648a788c731d8428489150f6e0f2c34b85090ec20f2c51289150f6e1a944e585a105e21c0c4b587970c711a5e53a83ab0afa143c19c86408c731704444422d94f218e4116458f865a18ca22cc4590856163c2ff40f38f3603ca34ac8e50b991a4636b89170da9106670b84188d0f185c34084be8a8f1a342a386818e6e372a33fca7914fa134c501847708e210b233cc4710ae119b61e2839c8b630634394401d8cda00743d6432194ea267419041f183e216c4654820483d729ec05e81eb037919ae53c84211019193e3d0884a8c1f30842bd84168c13231433080d882d70b94475863e82cf22d43308480811b05ac0b3808c8be726742f9460793fe01a437f4605840a22d22f3c7f1105d080e53c84d31426080a1b4c52d06d2210a2c6ca7b0a121a740bc45879a0618aa2b8c74114f9036606c85b11952228a256c4ad14f915a623a88b90c123242256c7a514261a542ca4139895a04e20e8c10703a1151e6f388808a1b379c44144bf9bce12fa280cde51105133e3b68dd089731b7c25c41a78dbe3742005c1a7001502a60548cf2894f02a467a44898152002a242c6790909120633c848888eb19e467841f183e21202239c1f1094d036606c848088df2434335445b8ae21e2a21bc4130f5500d601a843683271a7c0c9413591c204d2004ca1f0011109e1d2864e86f70dec53e426f84de29da212ca0f0e310ee6272869b0a01097e4d7825e82f71f540bd437f920e15a20bac85f0e5d04e62578139101d041e06c84a681370ce4320403f99f6108427e40378d0a00fc2f485a3006d01d653d889c80d3026c03481070d6e01d40ba801f072905d60fd8a78820f0194034c0690136278c4f38a79020e05d41ca41078b4e041a0c2c649030105d60948a7b06861d4453c83dd07621e1a034c09b14f605d435b806910b201d40c2834307ba0d1453c875109a60e4411981be830b0e640c2423391ca11c411941758d6e026c0ba434194f2134c267417594f606340928a770c4a03041b1839500eb0eac4cf87a5125101a619a806902ea1adc04d89e306820ee2034c6b70136278c4f38b3f10b6216403a85350c0e182c0348107072a1434196842508b611d41bf40758d6e2164248839100e90ee63078755024a041c1dc83dd07290ee60df80c106c60e521a0c73b14f105d642c89e713be216c53d853502e9026e04d833514e909264d7839284870fa42f3409b94ea279c4ef885b10b2090c35b885b0cce21641c8809a848729ec29a817482ab109c0d4409b94ea11cc4f38b3f11ca11bc36d88ff049229e41dc84d30a8e0384215809b0682090c302815488df29d442c885b167e279c4728a790e9e134c2c6846f085504d64198587026919d64d783bf047519ae192823701bb0374122431986321742328c9af0c3900264d58008857b087c15e85448c9f267c1d387d304c5179e134839f0731102e2f3840a8c970c2435941d385ca074a321c2a5023d15563b881e50aa911563a4845486f7284c1bd463b860a1aca317c0210a2e0962311ce170d5918761d383988c2b2804483879302462cc41bc407780ee2092047c47b011d183634287610a31182630c8a768bc720f4143443f877e10fa2efc2f5126d172651185c48b4b1e140fb4105820a0bea2cfc99d0ba116063d0843511a60ae453e45718b4a1c0c3cd811e88cf39fc74184668adf27fc492446b91f60b62137c05904dd055623581548a87192c2a1411d94ea00ec01a899d08e604721ddca790e9e0eea2b5c343103d04e612388cc804f009c09c86fd10890dfe3ee837e8acf23ac16a45658c9a0f32021c04314e915762ae83c514ed0ab623882ac8abb157439e8a788abb02cc01081b90a2e210c47d86ef04420f3453c431f85220c7a26bc90709ad12ee1728952897312e425d87371b9d153e47d840289f70f141c9420583e2081218ac4eb11ea15c2118c73d09a6284c1184119906a20cc08c831509f5151610f88a10c5d15063d0897904f9111615f883708ee11121e7c3490a7d06b653d8d27079e06b2292ccb11189147e3c48565023d039e174895281a7034c07382cc8a2b1eec4d58826849f093c53d44fd9a0e3472277c98d13222a2a276cdc30822236a243c90d072911b63d8819883731a740dc8517017a1d843d88531111111861b1858a88bf0d8c2c5437586ea230a1b8c04d06e109c66d786df04e1107e53c869312790dc602786fa8373107c2b180bd121a00840dc8517144a1d840498687079626bc4d3837112d60c0c2e086ed03321c743d08386889f0d9409342719cfe370c2088dcf097a09c2223c3c5067d110648689af06d225c21b8c90d0b960dc44b5441f94ee107a1dec3bd1111) (ReplayFast.packedGroup 6 0xa7e69288cd10761a34262829f0af6324460681f108ea19ac6728484853f36dc6e588c31c16389471b89070eb2082c0fb87450286188a0d5c73d01fd06064ce83cc8287092c2e440358aa20c2401a828682270c141694067944a0602004c5090012122c30680670246044c483808981120bf2089c48b0012183426c8067043e048c3d885810f4229f41f8832d072a0d7421388eb051502262a0899f0af9019e3b080090d0a18a201ac8eb05ad002634289070286122c57f8491011200d453e87610e7a28040d580670e7a157c14f89971662266c1bc86f704d21364091878b0f6210d42d380010012047c2638151022612ca033c451035e2bfc39e806713be0a020d5c48b09221cf421b855103a6049c14f807709b22cc43c583790b4e087c091811f0cce001432a8581112a1c4a0a1c48b006a1cf453a899d0b5e28042a0843312690236185866a81131cf401a841314fa1d8424b8821078a035c18b8143011a0e4c421890d0a8218c40d585850112191201aca7d0ec21cf419687290b6219940d7845109f6272c00080f714ea00d429a43118b0a210c2c141438e7a29d423d899d0b5e0d6c037816f02861e844bc8a011259050e39e814310f10c1e757803b10a209c20d5c03b10ee15aa030c04f00c1037606e81aa85df26bc16042db84ea098a154ca2f0ac1022602787bb10460aa402985c101110afe47d883c85530f141c9429f8a82218c266858284d3017c2274163892e172c0b1422d809e014c2c14229866a047a0bdc5bf02f5086e220839680cf1244245800114022754033811f0d4e028c10ac52f078d084606d8589024506d63db85348347108431540f580ca03d410a417b878e048a0bcc8c30a1904ee39e8a3b13fa1b3a042ca7d10aa0212073c7a510fd032e6db817880e715ec23a406f80e601bc22140c990861592011ca7d05c2011406380c90196008c073813b0a22084209ac99d0b5e1cf451d8a01120e1e4c09a853882f3133c2a34135878e027c09a829082b3254c198839482af0e9422941498d6e1c9209fc0cf0ce903be0b880ee82330bd429540ff81fe29d208bc2e105b5045636686cb0f8103fe2d7832081ef0cb431940f387ea09a2078c9070dd503be53e821707e20a0a075c04f00a601860308614818b1f5407940af920e181c390409986e601a44fa408986720aa2042c21b14f901fe53a83a700fd01de39e8098809700fc673824680770f141c9401b8b8608a200bc51705a9003e53c869306810006057817b13ce03c407589df001e006c41b804f0f6e000401d804b09161e9c11589a700ee1d4400b407794f61324284876102f217c42fb83e508ee15d439883110895006e007817b13ce2744000801b00ee022453d8751010a1dfc3aa842280ef29dc0bd80af01e203ac4e88a25122a1edc03b89af09b2289448a87b701de17044b5833905de031449c85ab14e903be10f80ef133a022a077ca75018a0cb41c34017802e0afa042c17b01e2006c3db8001122a274407589e714ee022414f80f714f61d445128085144a29e4331851912c225040de83dd022d021653a80ef037a021207bca25030229e2077c3dd0d71022626f805f00a614241be407782921e9a00dc00111a9003e0078aff00ee003c53b8345015e05ec07880eb01de022400d40ef8f6e20ac17a808a81131edc48a8a25102205244f389d10002055a00dc0af106229dc0bd89e701e203ac4e889df122a000447c808901fe06541a28a250036014c26f80f70a16191c1be877101de070a07fca750b2623a408c83ba81df1d54211401b89b203fc00d40898cae29e203bc345015e05ec07880eb0f6e20dc245882b05ea022a020c763118d003e1a280af02f603c407587b7001e20dc03b882d05ea0562007c0af02f6279c07880eb13a2277c48a87b7001e125c412822b135601041a289ab018a25dc11684d8808329d42c988e902320eea007c041068a02bc0bd89e701e203ac4e88a25122a1edc000808914ea04fc0bd89df001e02f432b8a78801f05ec0578041011229d453b89e7144a03bc0d1800f0b9604543318a78801f05ec0578041011229d4077805f068a279c4e8800114f216fc007844908d210cc581895483470d140bd80eb13a224543db80ff018a143c0da869b14f504fe07b84d9018a04fc495415980de20120abca7908461d5439e832a822f031428740f794f2108c1d8800f801e18e2077ca77068a05ec07589d1144a245426c80ff003629ec34d80c58ca2177a00dc195003611242e586a6811303c407589d113be24543db899d0992164c23d808b11d62384474883505ae02f4062831909be21bc2b9856d0ee21dbc3ae8813022e0c7a020ca77015e05ec4f389d113be289417f830701de01040bd89df02ae29dc0bd80af01de0c2418382ff068a279c07880eb13a2289448a8195037a056434d865105ea24bc49b846909b2250407b808882b306541a281db0c4a06fc53c81cd0a320604121869e82af13240bd804b00760c241a289e701d627444ef891514f614243b0831d0b1a17c42fa83e30d36194417a892f126e16740d186a909b2250436e404194ea13240ca81bd008229dc0bd8309015e03bc4ef84c9032a06f451289150a1217ba020c625005202140bd89df0992065453b834500d229f401d80f113a224543db804109b2056422d81570746))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc27640a7814e192a04ec4970469010604e8041098e118a020c09d035601041df82c0835728042d780c90ec203ea064c99d0bd217ac329409d94ea142402083bf0ec2055c134809d1086032447d83710f25032653a8041077e210c0ab8509107a159204ec041077e0c2416981c5013a10e2020c0410a120a6c15d8041036a032414d8509147628f439e851b121a28040d542bb8b5e280448381810a06193215bca01120e00243b0836d0c8e0dc415d855a853701040648a7d09420b8416c88fb0a1229d41d5857d06d9032618681b50191085e148827c836b1cf4284831c82fb142439e8591000d050e7578e3f01ee1f3c76c84ed0b49032639e800680830024349873d0082050c0a48907140228f451d80c9006e11ec17685af133a193c3cd878b0f3a05ec369834900ee150c29a811f0fb60a6a064c04102863abc1a38e7f1db20c6453e829d1c0610846d78e8f1c7e303423984891a4a385c53a8c930c3207c4253850904d2032403083531b8605f445c82051951050e0208ed9063229f414e8e031b5e38fc606847309121cf46928e17063e14242bd82690ec232a475782590f9e32c46e181430822129c2578261097a0a5c26181b514fa0a7470b8e030f9e10446e18daf181a11cc2448cb10286129c2578261097a0a5c2618eaf0af638fc30c83a701c6085c1848320842f308420b88b910d2233441d868d1c4638dc3ac820b03ee1d1435688c31b9636dc672808c836b32440da8c2108ea21a4466883b0d1a388c71b8759041607dc3a286ad1186372c6db8169197a0adc3e386010bfa048c26c89071402085a0daca7d00120c2437082c10bc605ac4d78553098e06d4120431f80823b6418c8d2514ea324c53e829d1c2e380c3e784111b5e3034239848903e2129c25782611b8612f414b84c31d5e186418f820519510c86169884107290c7e53e829d1c0638fc45c8869119a20ec3468e231c6e1d6410581f70e8a1ab44618dcb1b6e3394046404180121424020831f120e2804190803708f60bb42d7899d0f361e2c09d834900ee150c29a86530fb614ca190c31f068e39fc28483191b5e3a3c60684730912349470b8a75192618640f884a7095e098413480611d5e0d4c0648dc31952081419040c9878a035c064432194fa0a747018e3f117221a446684b9052e130c26d84f310761a347118e370eb21c6c74b8ea707e60aac0f788b107ae3a8c7498e830e8a1ab44618dcb1b6e3394046431f8a121cf418f831d0ec2277c12c87cf0502000429a431f865a29d41d38394808328f402043198e7a14242c880af000d09a6284805304d10c1e70b830685470c142ec82a2860f139c1598e2285df385c26a84c31c460a7470080ca85671404340850c853f02343308484851f23ec28f428786121df2111cdc31246088a142c85b065109c66dc8dcb0de109ae0aa8494845329f4172844d0d6208a2128c9070b9108a622685e505d9088e208868c84370d6426e42158756196c0a3864082af0efc192861c829328940784143918207c209ac39310860b044868540824f065c2304121892a126a086c4190e89038653e8e03053a2132067c3f90929031e10d83948147160c296407d88020f9a02ac78b0a4e10ca01cc25d0245006e17880098a120022005ca230fa1002600484d30ec21cf401c868500121d84005801a80731a4c50182a5092200e400387330292028c21540398d26002447284d30072152c1a5822880371e4450987a511ca134c39e8069120e15bc003835108a2043426b865904a1002e269873d065a280c34280e1001629d407b400b91ca11ec43c879f084e0e52004c50900aa031c00d86191952002c2458aff09221cf43b080090d2629f47578ed9053a380c0e98c21020e32c446284a7095e38fc31886591a4a11440d7807d01261a4c09a86030c1615dc22a852f0f2501f664988a3117221a4466807d03fe385c0678271060e0eac0114055818e2bfc53e81d300a9031e24580c7079a28044838b3106f209a40918088819f38fc30c88b9053a044c0cd8daf096e09c40d18ce50615031e00d8aff018e01541d380b7017610c41ca40c795fe015418482d280fb288c2cb8035019e1a9a02ac2ef06d900d648381428037122c57f8a7d0d261d8439e8a75006a0b9430980550e7a1d84004849114ea00d40ab8daf14fa0b9403e8ca9001632440bb86131842036425384af114618c46e18e3f15fe3abc2088ed9053a380c09381b90c5e031c69285e90d62098467282b3097a33bc1238121052e2334185883b0cd61a346db84c51b96230c7058e251c6e1d6410581f70e8a188c3dd824b04f2288c111811f00360a62093c03514fa174a02aca01133a16bc10a8792806b09ac53a87610916060439e80350c5e17a457f87cf08f612442a880b701760a1c03b8127078210c41118667023e1ae43db85e700a909ae39e86930ec22bfc01a81b908a228ec2458a750302024c5008907133a16bc1ad81ab053e29d423d805304ba19cc33880d304d62384147426b850a09aa14fc2690246119410bc7a1127106ae2d7899d08f629f410b851b069e1b2422e8171069218fc3fc8938806b380c2088a7d0012124453a81131b8632a40058c9102ee30340f884a7095e066c6d7857b006a308423a8869096e12f414b8e3f1d5e3b6414e81ab0bd20a7c3918a2501e1) (q (ReplayFast.packedGroup 6 0x9a4004850905a609d432685650c2a041c421409f8aba044a010c00d00361424004809300421cf4349890d144a0b4c04f88fb061217041c486ed059a15e42f089810601027e16982c111f60c24236825e80c3219c115401b8146018400d879114fa2674483853912ee25d42e78a010f3a142423d8061133a04ec50086930b5e1cec0bd8837014e027a051c061133a006c483853912ee25d409d847b001a142405181b902b20602051c0610a12006c4ce89070a7225dc4ba85cf14021e744ce813b08f6280434985af0e7605ec41b809f06120b4a04fc3230331018653a87cb120e280400d800d00760184059865914fa1e9415282d511d6027c29687d70e2e08fc193885b0b99027e16a88eb003628044838a7d0f4a0de40da84d10702027c20f4061920e2804284801b04d20184051852d0a8215941b287db00ee1c5a051c01b04d2241c5008509015a028c47d86ee8147111405140ad847209a41e680610231006e00680ad0e1a006c53e8007080d02b600d8a7d015d006e056800d004202c400d83a70729006e53a82c70b5e1cf400680ff023a1c8c3888149014e1acc00d8001051d02c6056800d004218ea056c509001a1cf401082750c6629d44ce847b0a3614f413184c70f360402032ca7d0b2a07ec03286b6810f29f4109820f051a0a2a041c4210c5501ee4cf83a70cf50106501833509a615c2011c1f5010d003600685af0e76241c50080230d2601ec08e80ad0082008c006840705ca113439d85af00f604744838a0104360bb43c5879b1292253c164811f05e217140418462815b29f415285f3129e0b241ef811e80f700344ce85af120e280401183bf0192010403d8a3d14760a9c3c882ed0f1629f43d4879b129e113405382e505120b241588511056a1e2404883170ee207840fa849712220d842148147073101ee349807b0a12040c2aa812f012101ee48380f11292055c29c400d801a29f4020802300f60cf419d84ba80f7008c175400d801a1cf4003400d94ea01043d280ad120e28040648023083a0efc34980991292258c4af893104fa169c4cf8399001a0cf419d836f00f60a8c0928491019a23ec12040ad94ea055c011c04101c6008c32d82e9016202b41e081f714fa1c3c16c88fb0012085648382ed0fde1f7c11541f78082038c011865b016202b41e08790804701040718a75075607dc42880230cb507de057873d000d038e28481f714fa032402081d301c61cec349890704520ae400285af14020d5c29886c706f900163d88831000907de071899d0f4a1dea0acc8370645050e39d84d311ca12ac1bb41078f62097a071cdaf0082349470b8a75192618640bb84891d5e0d1c071810714fa029c61080d9094e12bc1308143114632a20a1ce8f1cfe38fc53e829d1c0618c46e18411097a0a5c26184db09e636bc45c8869119a06bc7118e370eb21c6c74b8ea707e60aac0f788b107ae3a8c7498e830e8a1ab42768db719ca0232083c6570e7a001a071ce3f192605dc2448a750c3236bc0208d251c2e1f3c6e1841119ca02a42578261097a041c32b80e2820f29f4701829d014e0a5c2618c2101b233bc12388cd035e388c71b87590416050c6db808d114632a2071c73d000d0326083815914fa010422685af14020b9430980e3133a07dc51e8a3b0cbe0324083815914fa010407182e5089a086a064c0c90a2600dc32940c98e7626742d78a010ec2096406484e505f228043068907111624d20fbc5af14021a9421e851301920d6421f406792c2019a0d7cdaf1b86104416f415982b2041a0a2c73d000d041e53a80e30082085471f81451cfe041c53e829d1c2e380c692842119f6324c0bb8489096236bc13086930ec218a43068353008218c46e184bd052e130c26d8347014e308406c84a7007e233441d868d1c4638dc3ac871b09ea29d430c8eaf19ca33bc48c8db709da1ab43a28e831d323a9c1f982ab03de22c41eb8ea30952127c24d849507f222d44518ca8828b29d40ab80e2820f289453a80e30d26010450182a7120e02bc3d28a3d14760de42b781070b660a14318821f054a0512083c701000d038e02080e30cb6184428b80b1015a0f0420188fb056d038e02080e302b229f414e8e171c0618c46e1860d0d261d8431483531a4a36bc2108cfb014e308408384890962098425e8297098606bc76c8e3f1d5e07dc0838ce5015107de01f88cd10761a347118e370eb2082c0fb87450d5a13b46db8919020e32a4658860919ca33ba0d7c0e302b229f439d860d0d261d8451280410a121a940d78a3d1476272c4ee89df014e18c417280010a6a13941dc82f90fea1b5c355829f14fa0fc414187a9133a0a6a14fc88b0f150a6e445893882b300dc142865f0c85038e0208a7501c60eac0ac865b004621420acc0e314ea0cfc05c40e381c60d1c7478e3f053629f414e8e171c06183434987610c520d4c02086311b8636bc6928c9302ee029c61080d9094e00fc466883b0d1a388c71b87591cfe1c6c74b8ea7084233ec24484b104c212f414b84c3041613cc75783f3055607bc45883d71d463a4c74187450d5a13b46db891919ca33ba071c29b14fa01041728a75074e038c0ac429b8cae1cf4003414585360cdc08f86670f121244241822b04b223f44788735028a2a2a14dc707000d08d614f880c836b100c35c85ec8357) (ReplayFast.packedGroup 6 0x3fc13084bd007e233441d86170bb630842bd82010ad224640328db705de0c1c1558e8f1c2e3abc2108ce5047a0fe424a8e0d0412387c105809914fa380c14e849b028a22ec0d98e3f093d0aae53b82f0854b055c0768a75061a29f2151cea90bf109962b984cd0a321dc40de89510385085e2118755076209940e140b194fa134c058405180a221cc284864d0eb61d9c47487e111c21f6c10b429f89b2048c220813484eb29dc6068473195206ac6728cee83d3339418541cf9c2e0a741e4407d839e09d403e414f8f6a053c1c8407d83d201f41b083b715120b8c0e687e880fb0fac03e429b8a1614243124295860a29dc13a858a85270c1453c8a77078a195c13a8392851f14240048366827b127409e428d853a13a2145c29d09890a2621785448297052c13ec3471d1e124c75384c50e9a136c0a1827c850b25ec2db40b194fa01a4058416382c60902141c57b18423034677819314ed09fe038854911ea0bd440c83bc84fb17e4741825284eb0d0c1a2875105a500e653a899d08f6023c110826309b21e8401c82cc84e319f412142539d1e0d1c31041e384a6092c0f140ab92ea25dc05583ca847b3034610820102cd069e0d3854680470f0c01140b594fa02d4149823c84cb1dc41cd42558a120952121c5750485097e2ba88de82530cb409485c705a209243c142558ec221ba121c48b0df108fe067810c847b0b8416c40fb8ec203ea008c0110ea108c62cd8122845302a407f421b85ba0e7a107c0bd061e0b4a106c30f08720b4a100cc0d0c1d07de1388e0a83eb3a0c25483471d45079e74181250392038c0f78683019907763d2899d0ef5057673f815c82b33a140928347028605620a8c74d02a1072e3a688bb068e061a0a8ce83024a07240e5815083a706bc03281d19c1606120e5c3471d4d07261a3811c837315cc2ff41b389ee06ca0c2c29d0369051e3ac820b028622ec0718ea7028e07ba04cc9070131054e51387d08297019445e408991ea022204cca030d16289404c40479b8636bc41d8065008d050606681ee8213072411e40479b6e0bbc183815c808b011400b810914ea0d0c1a288dd07b901160c2801714f6042453a81cb008a054c29680f7072602cc132814b05aa2cec50987a511ce1ffc3c780470281054e00b810914ea1a2c0a983fe808b29ec53a80450bae1c9c0a58392830b005c53d8a7d03a50426318801714f607d43c8832d02121c9c0f681dd072a06141d18242830b02cc06a410983ce07d43c8832d002e29ec0dc86650a9e2894501861f05e2267435c81851676196405982d511ce042423c87a50ffd042603481d114061e7c08480f883a3289447e87d7140601a45128b090efe07443aa8123085a1e7c084c4cb05e6199c08482fa830b08e40c2892a83eb005c53d8a7d0cb1079e00b86db14f507862498ea707e613143a684db1d06050c749827e83a702cc2e941ab835607c20e8c5c100c619941ec41538ee20992055c75d0ede2a2a022ca7b032e0654428833f008a0d0c38f8153015506e653d818d0f9106d626284e902b906ae33085248327036433080a0830f13dc0ac415181c605420c0c48b00ed05f606681ee82333a0c08c415f9b86104425e415d89b61d64279849302b3038c753815183de051e1f980cc828b38cc1004143852a13d2092c2951d31047638d84f482331c6c74c41139c461352083ce231c71040e24484b081ff122425740e39db20ff206fced90949033676c820c80430c5c01040c995f219fa011c41b004502d606f8a7c80e7036403940b18d2a29f2057c1e714f502b605183ec814f1214051c1f108e9007e3b08509003d02860e888c4813f0dd470540659b5e06aa00bc017001a019434987688113061c2ea4065801a02241a183450afe174c256401794fa022400b8009028e174a00bc065001a29f417280170819022601d800d0f761ae403b82eb001101de47a824080db23d44164065801a074c2564041899a0542010c15f02ba172c3b88668803f122c2ba8314803733ec2108586801b006c00f8021001a0c9419d833d121a0bb43d28a7d07ed003600d801f004200343b08509064a16bc39d869314022434176899d0f421e6c2b1865f0082142426380770aea1af2020c5350ca6064c0bd88910c9a23ac16b40218036007c0208a7d050a00840068a75064a1e9436d81cb0a122804486873d0b2a134c4728231107205141e884ab00ca11a42d3806d081619e4418887880cb1e2c08486bc8083008400f801b06760cf41fb402180ca108400d801f06720224757800d0e2a0c9473f8e3f053a385c2b1819b013e10446e18c9302ee122460681f1094e12bc2bd8021184211d44348daf096e12f453a86190082068c41d86170986136c13485091db20dbc1b5817d1c0606bc7118e370eb21c6c23387450d5a13b46db848f0146079404e80a0814715ec67d848d1951028616a825511d60ae432680050c29022600d801f06720522020cc9303e211d467284848043003400d801f06760cf405a830905a5007e010801f0cbe29f450186930082216c0a1401f801a006c0108a7d0112007c486843b0e1a001a044c02114fa1424269873d14061a4c0fd88e50e1219fc00784590d6e216c43080a102120b3a010c00d00421964284801b121a09a405181b911f620f432680890c29028e010800d0cb2))) (q (ReplayFast.packedGroup 6 0x11ec3a785af0886044435080b105da27544f089cb14f6093c0ec802b0072075c4bb88e90fb6015419182388023000c03089e113be272c53d8a79002216c403d4011802229e40588003005201d203dc3a714fa077c3cf88e509a603241b2823108fe11a404b4075908e23d413c8a7b14ee1a8431281e505361d5401580c30182075c1b187bb01360e543eb812b0d72058c11d4029800629dc53d81d90c49004653c8003002210446e188470af6308475780b1053a385c73f8a7b1a4e36bc606847314ee32a413a86190d4218940c98417005633942538139048e023425e88cd1b6e019471f883b0d0e0acc183875904fa387c7058e0d1c0612541868c9302a900460588a7b038e0c1403e400394f20ae403a806113be29e41408003002200a4196863314ea199c3eb8a770b460e4c1ca813f00f500a627589df050227544ee89e1139608ac47a86670b4e1e2c26c85750569004653c801114ee0a940018a7900c200444f089df005223d4000832d05021eec132808a80531f3c53b401194f2000c275806113ba27844e58011000629e403089df050227544f089cb045605c406b88f5018a087c53b82f10f760122008ca750e9e0bb44ce85af0f4205ec02682b6800729e403089df0502277453d80f714ea0c3453e800300220cb41f4834d0812199c094839505aa00a410d401194f203dc53a830d14fa0a7470b8daf1c0610846068473192207c4253803f19f630842bd80a31a0618ac69389191b6e069c2ee810304c212e426786871d5e29ec73f8a7705e238fc14a87590295000e07b8a75039207d42ba800314f20c3453e847b0e9e29ec10988eb0ace142c0088a76842701844ea8a7b14f2193414a800104720e442ac85570b8e19a20fac06114f203dc53a847b13c209942cf41c994f203dc53a830d14fa0a7470b8daf1c0610846068473192207c4253803f19f630842bd80a31a0618ac69389191b6e069c2ee810304c212e4267868705161d3c757806113ba27844e58a7b1cfe0bb42d781f90f4232a40bd87c70bf638fc14a8689092a1d643c2849b1d06127c4648125023a07d207bca7900c229ec10980f7139627844ea822b06a63abc4ef82811a4e36bc2108c0d08e633ec081826113ba38fc14a8dc30cce12f42d3878b09b215d424581c90a16193415f86ec839329e4058829d1cfe385c03089e1076233941a081c91c06225a109ca7900c2272c4f089d504560d4c70b8d271b5e1084606847319f6040c130817111ca035c53e8e031c7e370c14e84bd052e130c07b8eaf1cfe136c67281c99cfe29f414e8dc31c06385c2bd8a79084233ec6938daf181a11cc0548283007e24644668db700ca20ec18387850eb23a0c09281c903ea127c24d849507f229dc11e8ca883eb3a0c25481f5054505c653c8061139627844ea822b02e211dc15e417194f201844e589e113aa08ac4ee89df0b3205c423882bc82e3048c140854d023e169c4bc878a80230fc42ff845d02e2084c0088272846329f40ef84d311ca1e7c11840c994fa2394269850b161e0ec4064853a845716cc3b885a0837313340dc41e1927617ea0ecc0c30182117a0e6c1fd0119053e17181cd075903e64838a010d16289434b406194f203e453b814f00c20404006403782ea00dc29a811f0cce1e52080c0c50201053e13c800c80c329e407c829314ee00340a780090f760184075832d0ca201da030c061065a0e9c1ca4061829e0a4c07c8a7914ee00343498a010dea217c4838509001201440308b3b0dc2199c47585a7084a1e2c29f834911e61452030ca79052603e453b800d029e0024284869314021bd439e88a900c101463dd873d04d223d40eb8077045626bc02881350245053e53b82f0822b14240ba87bb0d261cf413488f503ae012424c8666820b17fc283814e810b29f4472808481f329ec53c8a77020a03e435086250eaa142c07585b103b103e60828a7714f629e407c85b114f229dc0828a7b0d42176c312850b0186030407c829300560d8c3aa81e10f761a2c4838a0110ce09fc35c811483c3349c606847314ee32a40d584a714f6176c61082010af615a443488cd052629e408286a10c4a03e401580991c0606bc2108eaf068e39fc74784111b8636bc07f8261097a20ec30b8e17053a17746728e3f0eb2078470f8e0b046a019210eca7500a6013c353899d04b9076653e84d311ca01a4064853c83af20c410f83650439026e3dd87a7049100ae06180c106c629dc0f283bf01221eb400e86270056016c1f7805d03b2075c095809a81f329ec0f28a7d09a623940348a0301f20d94374826c820b29e415c8a7914ee0a4c34582ab04f223d41298001065a041453c815714ea0c340768a7c820b1eec132808b0fae04143334253852629dc2ed8e3f14f236bc6938c0d08e632a40d58c210af608042b489191b6e370c253803f119a20ec03282b31d5e104407f8261097a185c2108cfb1cfe02c414584db05e23a3c04c83471c0613cc705828d0eb2124c75385f904a63a0c09e849507f2339411e42bb8d162894324862885731a2c29841058582171c33a408b843e08e441687a70246124417a811f020a022a024c239105a13642488048856f23d410f854501162be43d085d106ca0ad6245856d0563142c0a642ab94f20a4c67d84111b86349c6d78c0d08e629dc65481ab094e) (q (ReplayFast.packedGroup 6 0x125202dca7b14ee1fac06080c311ca29f4475814f03b60e9c21880fd0ea220f41ce82ff01e6021a01cc3f919ca059a019c4111c2e00741a38e3f1a4e29ec0018daf181a11cc53b8ca9035607ac2538c21040203fc2bd856904c221a446684b9006607943f581c30a16030c06087550c9a06e421887cf1b8620ec30b8eaf0c6629d4648847b0b5e26740ee826306b629f470187a1053a06bc49d8123098617740b4816f00ca02443c28e8f028d00ce6938daf181a11cc53b8ca90356129c07f826114f607ac2bd8c21040215a443488cd0972007467d89191b6e133c34382ef0f9e019418380390a16030c060864d086200cc53a874f08f6267404782630f420aec09140399c7e1d64105801d14ee1f3c75780030d1610840f58ca91c2e28041a38d270762108c01c87cf1d5e15ec71f8d270006055c7478ce5028e08f411f403994ea324423d899d03ba098c53e8e030f0a1e8414e81591276127c2fd812080671a2c0f58a0102ae187410b8531135e28941c58122806329f410c8594803b007448380eb00c200c413c8039140229ec53b81e50fd6070c2858755037200cc53b80390b1500ce06281d701361f5c333852d0d7214840c787db0c99007603080af007229ec53b81e50fd600740e140319d5e0184057803914f629dc2c587eb0d420a6c00e890701d100760618a770b1607943d683bf01220e6400e80a1006600c402d82e707660172050c3bf02560e72023c4111b8615ec6108d271b5e30342398a771952064c30c8201094e33942b480dd010a04e412381a31b6e011c25e883b0d0d01864838003015a289c05084111a4e36bc2108c0d08e633ec081826114ee32a40d584a7007e233425c8dc31076185c34580391c7e280473f815313da380c75781eb035e3084100857b11ea15a448c80651c16034c285806104be0e3c075831b036a3a3c2da40ad8142349c53b8003007238fc75785db0af603242da40a194ee162c01cc0eb0071021605088b91a4e19ac0b480dd192101462b180848073000c05880ed018a12b42088dc300a202bc2bd8c211d5e243471f8a011cfe349c53d8daf181a11cc53b8ca90d42189414d819304021d542b184a70ad206e40eb8e8f01fe21a4056834714461eec13088cd097a20ec30b80390822349c53d866b00ca14040c28e0b01ee380a01cca7500720bb42d7899d0fb61a8c037806c81ef134c119890081db02c40288eaf121a29ec076850b0ac603a2076c0510c4a29da074c4111b8602bc2bd8c211c7e000c5008d271b5e30342398a7719521a840c982010eaa129c2b481b901fe21a413088cd097a20ec30b80470cd602b60c9856901ba29d4648864f127602b206ec61903d102c6028890d1402035c042850b14ee193435083c50eaa0c42028ceaf121a38fc73f8d2714f6000c6d78c0d08e633ec210868b0206098402884ad02a6380c0588dc3082212f414b80dd017a158c6108e8f14ee32a42bd8193068e08042538569007e006c48c81d280a3000c0588eaf1c7e349c53d857b00a202f42b180c880a315ec6938daf19f6303423984210206098400180b10822370c25e8eaf121a38fc53b8ca90bb606ac1008c21094e15a401f801b123220ec30b804715d638fc6d78d27181a11cc0d5857b0bb630841008569123236dc6e184a7007e006c41d8065060e1d642088cfb0842040c13084bd0c2e0bbc73f81f90762385c001868b1d5e280421180510bb630840df84111b86385c7578e3f1a4e000c6d78c0d0c32339411e83f9092a04340ac8173192604dc1cb405199f629d4648830d133a173c49d86e7035229f47018785092a0a7402840dd80061a2c5008a2713da034e3458a770bb605340de84910362171c12540c9984236bc67d8c0d08e6108408182610822370c25e8a771952064c10084a70ad200fc00d89191076185c023ce7f1d1e0d1c02340b18d16243450080d7010a142c3268a77078a210c1328582810b0c141694061899a15cc27187b90bfd01464268158805313342b98130800701440148a7900061cf40308a77001a021405889dd13aa034c06487bb074e194406e40c994ea11ec2d484430a59001e39e8591000d02c653c802900a2000c0ab8a750162103c2828a7d0a121642058c00d0d0a1d841544085865a014203ec685145e09da028ca7901d600a653c800300520144042807d00020cb4058802914f2000c39e8051010a03b402f40b194ee002401b8a75074e0e52042c509000501f601487cf14ed017e53e808509a6239403c4051801a29da015c04d00be2192014ca7900c2000c0148a3d13ba28ec015850900fa29dc02880b114ee0bc2058c6e10d7223ac1e7824480a329e4001805105e101f619c83450686014421c88748057000c0308a79005229dc17b85091476277451e89cb0e7a0f1443b807d07260f4c1a1881f051e09a4045875b0246238414882670f5200aa028c7bb11ea29dc004824100a2025e48686b8811709a432e407d878a04d2015c3c5070d00a653c8003001a29da008ca2f0d0a1cf43b08a7700120f140bf8135107a088447e400380c229e40018011139627844ee802914f616c405840298b5a1e2c07485e11606115a008c029002229d453c802b000501ee3eb86670a5a01d635c824d047500ae394830d14f900a6030800314f2004453b86250a1629d44ee899d0a72) (ReplayFast.packedGroup 6 0x1e4c3d0863d11d61ffa010ca7700423abc0088c21181a15ec654841719ca064c6778d270c3202340328a7d053a385c70184730152091c46681af0bba10446e18daf0452098425e8297098638fc3c2802d068e055c024402d800629ec4838e3f14f228044ce85af15921d3c008866500aa011c0308090804329ec01080bd06120b4a010ca7d053a385c0088e031a4e30342398021192207c4253804b119a06bc2ee84111b8636bc67d8a790842040c13084bd052e130c6548205184201cc48c80651c16073c105857b1d5e29dc23d899d1c7e00e43c288eb02d6056413184cd00fa1e8449d85fb092900ae26f8028804329f414e8e170022380c6938c0d08e629dc65481ab094e012c46681af0bba10446e18daf19f629e4210810304c212f414b84c31d5e00840ab8e8f1c7e00cc3c280651232339467740219d5e29dc30c8a7b1cfe38fc01080bd06120b4a010ca7d053a385c0088e031a4e30342398a77195206ac253804b119a06bc2ee87590822370c6d78cfb14f210840818261097a0a5c26181f9040222e448c80650f0a0564672807d010e033a008c01114f200841868a74804300ac0088a79004207ec39e84d311ca000c332850900f2284c07a402b804229e40068a768043008453d8a77000600ac1d3866d0d86009419787508057004453c8a0314ee0f1426988e5000619943d286b501d6241c42d8859108611f443882ad01cd008653d8a7703b200f2008c02114f600ac28482f7005a29e40018a77078a00ec1a180110322015c0cf402d94f2008453d800d14ed0086015802d00b229e453a874f00060634332899d0b5e29dc1ad83c5024e015c517813509d60084031867d024616fc0204059805a000c01584eb14f229dc1e281d9024e0e5c3ab8057145e04b4010402d805629f40018195032e23dc18280c30ea20b641d7802d07b5014670b829d0bb900ae53b8a7900a21cf450080030cca1f3c284802b078a028453c4051878a30342398ce5045202a453c8a011c0629f46d78a7b1a4e083c1308843184215ec0c9824719de233425c829700a2241c04a86190f9e04d4116836500b2014448380030cca29e45008a2313da29ec53e820f078a210c3e78e7f1d5e025430c83471d1e380c606847319ca08a46d78d2704c202a42bd8c210326091c46684b9052e33bc71f8ca904020c2c3358db701960614705868902aa324c23d85af0e9e01541218603096a0cdc12540599c2e0a7418286ef0986075402c85430bba11ec0658c930399025602883471d1e380c606847319ca08a46d78d2704c202a453d8a7d041e15ec6108193048e233425c829714f20f1471f8a010006199453a8c910b5e1d3c0538ca91d5e1f3c09a85891cfe24ec33581551b6e032c1fd81d080a329ec028858a805f0efc0e2802f072d023e6068c210af61202043cca914ee15ec11e40818c32181203ece1701c101c651385090ec216ec040840d10e6172c24b830302b60efc1c540599d1e0d1c02c406f9c060a7404340499d1e012200ec3a7001a1a6400487bb0afa01da001c01d000629e40068a7680b33abc71f87cf02b9008e05e82d28007000c00e808f013a29f4483869d144e01c40378a7514ee29e4500800901e2094451e8a3b115e22b404a873d14ee035c284802300b20f1401d87cf10860f3c134807d0d220a7c49a86ab00f10256001801d04a222540028094811f01c41848a77077e023a04ac7bb0612142403b89af058203ac04586ee810f1274043402394ee008c0f980950612105413786e1041a14440b68225080a0aba038c01d0ec21424001809b120e09542068071003e227c04984d90922269c17d871d04960dfa04dc06f14ea29dc00e850900060efc53c817502ae103424884ff0135028650080d7120e210c3268582800f2154003810a813b288c48389ff10aa0a6204dc4eb0ec20be42bb8313081a124400f8255144e03144218a79140205d4375813b0a52047c51e84ef0b4e149c439406f803a29dc037800d14f1023e1698393016e02ec3bc406f80de00743a18509018a1d8412c853504f229e2043c28d05161d6410581ca80df01bc05e830905a501d653c8463098e0402037ca77003a01bc0068a7880df007432f8509133a11ec06888f5018a096c03788f5003a142453b800300ea29dc0f288f50a1202740b24075944629e400480f104a21c54424406f810206643d082da803b007453c406188f609c202ec1e3023d016e4cf857c80931d6410588bb030d00ce1a38146803b241c019801d14f629dc02481e503861d543e787eb0a16030c0608279037210c43198a7508f626742da8a23043a087c04d87d700ea199a024c03314ee000c500868b03d6289c4f6885f10ba00744548895115a1f3c0248a750e9e16bc4ce82bb04ca0014091806f0562097a024ca270d16055c1d3828504ca087c02487d70cce15f41654033882200cc06b8dc31d5e23ac53d88e514fa0a1c2bd8c21053a380c70b801d068e38fc69380031b5e30342398a771952064c10084a70ad203fc4348261119a12f40d782970516177401c805b0c4a324402e80c3018210c421f811b044e0d7c103405d9d1e051c3c280650cd6339405340399c2e29f414e8e031a4e11cc53d82871842064c253856910d223340d785dd1c7e1d641058eaf19f6246421080650f0a056424f849b0072)))) (q (q (ReplayFast.packedGroup 6 0xefc08d812f0b9e02440b0891c800f29dc0db818b0e2a00bc439400194ee001c0058a79000a004400183dd0a12000400782f1001200dc53a83a70729003e53c800b000e0014008800101d604540038a7705e1001e0058a79000a1cf40018665000e29f447284d302a607ec0c18a030d8a02fc0074007800a14240058005002229e453b8033005a29d400f82a71d1e32a46068c93040a11cc0d586191172349448c8065144e001c7018e0b1d5e36bc6e184a70096006c41d8db7056610442108cfb020612dc25e86171c7e01bc24a83f919ca008a00fcdaf0022370c606847314ee32a40d584a7009629e40168c93040a29d430c88b9003620ec0198d25123201946db82b3000a002c51380071c06382c208842119f6040c25b84bd0c2e38fc75781751cfe00d40c28e8f001600140088a79000619943b08499003e06c43338066806b002c0028a7904d2007c1c7403394f2002c00280330e460cdc25a8034806729e40a48004805b29e40028a770016000c0168665037606dc038830905a500b628480c502ea14d407d400b94f200140068a76800b001453b802d00161eec51785c105e20a1404b87c0805b002c00880c5000600141ee8a7b14f206343328033005a0e4c3eb827914ee047c2e38674806728040628a2714f61334371802909c6115c3aa87710b4e0704285805d017a23d42b986ae805b02243c64029899a1afa011ca7719520202010c4cd0a3a11fa005ca7b113a002c7578daf0022370c6938a79000629ec002818d181a11cc67280a9007e233441d8c9103e206b46db8065060e10441148261097a185c1778a751c2e108467d808f061a29dc1fc8a7d1c060bc424a829d1c163a3c104849d093638fc105874d093e22ec74284a309ee3a4c151400b800629e40088005001600044ef83dd00421e94140858f0a5a24a4073402194f622740108a79000a002c4ef85950022349c0018a7b031a30342398ce5015200fc4668e03035e014414e8eaf1c2e10446e18daf0452098425e883b0c2e0a0c48c858f00ca39fc7058e1f039e38fc13e4021800a0bc453b400b94f2026453d889d14fa00446938a79000629ec002818d181a11cc67280a9007e233470181af00a2385c2088dc31b5e08a413084bd1076185c14e84c3001632440f881ad00ca382c0e7820b1c3e0f742108cfb011e29dc1fc8495093638fc0a2849f1d0a049475785b51d1e06ca005ca7d0022349c53c800314f600140c68c0d08e63394054803f119a380c0d78051053a385c2088dc31b5e08a413084bd1076185c71f889d0eb20a0c48c80651c16387c757858f1cfe09f41788a76800b00140108a7900061994483800a804329e40028021061a29d2010c02114f602f40ce40219b5e00446e18d27181a11cc53b8ca90356129c6728247119a20ec30c8cef000a07746498205011a36dc0328307082203fc13084bd0c2e0bbc610857b02aa125471f810d002b1d641058eaf0066079c74782a71cfd001653d80050612008a002c0150af630847018d27002230346728029000629e40088015000a29ec0c48ac90cca280401083a705820e34243866f135e1d4412281a10f021eec493897903020842014cc91014e19ac0328e0b0022380c53c8c0d08e633940548c9103e2091c53a857b1842029c04181af14fa0a342088dc31b5e08a413084bd052e0a2c3a7847b04f2000c3328a0107c2267453b8ca907761334757827b1c7e00a416089af077e022403d8667049a08da014c759041626747018a7d1cfe1e4c0f387c704d604f2010ce7f14f228040018011002a001470184111b86349c6d78c0d08e633941148261097a0a5c14180a910d223340d78eaf14fa0a2c47a857b1842199453b8ca90c32241c1008e3f010a136c0328e0b051a1d640f3813d092a00643a783bb0b5e2674360863700a900160108c9114ea29f414e8eaf0022380c6938c0d08e630842bd801514ee064c253804b119a06bc53c8ca9040215a448c80651c160a342088dc31b5e33ec210810304c212f414b828b09d6289c0018665140238fc0168005064a16d2002ce8f120e00cc4f6813d112a1254002802903c100b63ac8a790b5e28043a78011184230342bd8a77032632a41008569123201947058cfb0006199473f81f902a2127448382bb0c9e12540bd87c70bf5008653e829d1d5e00447018d27181a11cc610857b14ee064c253804b119a06bc53e8a79195208042b4891900ca382c14684111b8636bc67d84210206098425e8297051638fc0108a79002238fc3ac8eaf14ee108469381571cfe07e40a8849d092a0fe4672808680433a3c019813d092a0fe46728086802b005453d80bd06120b4a00cca7514ee1864654857b1842324c6938c0d19ca055200ace171c060044606857b002a324c6108a7514ee18646938ca902d201947058e1f14fa0a746728155092a126c0a2847303e2129c0fe856910d223340d785dd0822370c6d780ff04c212f414b84c3039e082c75781591c7e01f200aca7b002a0c24011401594fa0a7470b80111c06349c6068473000633940548c210af629dc0c98247119a06bc2ee84111b8636bc1148261097a0a5c2618ca914f2008464880a70cd6019470581cf04161d3c23d86650b5e267450083e106b613c41dd8eaf01ca087c71f878502b201f424a8155002a00643e3893b045e) (q (ReplayFast.packedGroup 5 0x1a2c51280eb1402066c53b86bb05fa20fc07c85bf00561d4c010810f0ff61fe4055893680271d3408c81430099000e0018a790002004c4658002802729ec250873d0d2607ec018400394f2000c53d800d14ed000e01f8a790d16289453b8001088e280c1d58851072e19dc025801d13da2164001877306621d443168013066a0e44027401394f2003400083550026130405c4003807e289453c868b1406000400e89ed10b238fc26983831d1e30342398ce5045202a4610857b0006091c0068d27119a004417e876506ca324c053866b004e0b8443687ed08d600ac0284027868e39fc01f8001003a29e450184d31c2e3804111802d0052136c47287a506f604142798755005e010c0f780cd006a124c3ac85dd1c560b140998047004d014612f883e809f29e426984f8808f095c472868e805b370c41d861b044600b426d84f3005e07bc06680350926011c3ac404980920332026c02f006a05f2025c001075615f2024c493006900fe01f8a77001a29e201fc04b0092000453d80050336030c1b18a790b5e1d3c45982e108d6142c296825f0d1600fc020404b8092080c53e4049800229d453d80491052066a024ca7d00d229d4000833f00d5011e2ee81071c5638b41628e1f11b2027a01dc04d09c1008e6e188a70075007e2398003094e007c33080228043048c1b2802080831a2c50085b90e5500fe000820301de0f8201ecdc303ed00ee2088178804b0a74012403988e606ac53b40379d4e037a01acea7116d00ce6dc84ce805f3abc071402d897e044a014c2970225009625f84c48047028c434401f917221a200ec90d0729006e0148a78800f000c65484170ad2001c53b401183fe057a005c13902bd001e1858661014d0016060819a8007064c53b4001800a29e400380030cca002c0008a230e7a014c0278a0101b61a9a007c57d08de0e52003ca79000a002c0008a7701d6055c00f4001801629e4002873d001e000c00083dd14ee1ae4003400f8a12017a003c01100161eec0028a7900ee0bc400440018016001453b8a7904a2217c08080010022001400e8a788003001453b8a7900020024483801100161eec53c80050e7a14240eb806d00ee016c00d40018006008c012800b000a027470180110822370c6d78c0d08e629dc65481ab094e03fc53c890704a2217c0808ce5048e12dc25e829719de055c73f83bf0c323abc51180f11c7e000409a83690cde0f54003800f1a4a324c4668205035e0234145806509b6382c146875903ce04f424a8155184209a400d8288804729dc175401f80ea29d200dca791402002c002850904f2199c2d388710a4e1f6c045400f94ee) (ReplayFast.packedGroup 4 0x370c6108cfb015208a4208828501b213f42de88cd002220340d7861b005221ec70f81070eb20054105800d0e9a39fc03f833280270ea41d082c3070a004a005c00714fa0a9c0ee8a74800f0b9405982d4800b0014010870f0001001601080050002146c3b983310ea2066a002c003004e00747018021181a11cc67280a914f2000473f83470842066c71f850b01a202f46938a77195223d461082010072097c2bd801f0036001c00588cd14ea006440686770066008c7478dc3007a229c14680250009009e013802100020fc400e8003016900ae001800902c9009e0108a790002009c2d7874f0336128417082d911f6030c06083630a16097c2968040804f0084000819b018603041b18a750f950076101800314ea009c5118a7900020eac00e8816804f000401088290335001626d80048043000c2568a78801b124c08e8020800b13cc002400394f2000c53d800d14ed00160178759009207ba001c00314ea001400082e1022e066c235850b04be006e000890714f21a2c512874f1402148c2d7801b02f613643d881a5018d008601a8037028100160018a7514f20c3453e400394f200840018a7d00021284002402194f6003453b4005800200840018a7d05c200143ba84310f950086000800314fa0b8423587ed04be0eac00e857d14f2))) (q (ReplayFast.packedGroup 3 0x12c0058389018e209c4bd83b50521003e007821f104d004e001800d11ea000453b80090429002e00188f50015004600884ad0005004653b853700021284170876b0055003600684ad0005003638780008017000c029803a800f29dc36d8ce5008a1a2c21080071c0229f400b8d271b5e003471f800714fa36bc00b80b30212339402284211c02349c0058e7f002a21542038e170c62035453a8c931b860294150863502ee10446108cfb03da02a411480d909fa16f44668011101a06bc30d802910f6136c70f81070eb2004c3374015800e1652006ce8f0ed2101c5128907068e385c53a8c931c7e18c405282a102ee) (q (ReplayFast.packedGroup 2 0x40028a7a80030044000809d00050006004800b0006004413c8a7d0e7a0004128885d033614d4068891a801729d400083ab0cdd002600c8015002600041d28003001a23d43dd8a770012002c2be800e802b005453a401994fa0004250401580020eac0018011001a024c47a8a230f7603c451d8a770012) (ReplayFast.packedGroup 0 0x29e453b8001000e005c53d4001800214240028a7a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00400a00000804000a000000004000800088404000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00400a00000804000a000000004000800088404000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00400a00000804000a000000004000800088404000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 74, 82, 87, 91, 107, 122, 157, 159, 174, 183, 205, 207, 218, 229, 231, 234, 243] 0x804a00400a00000804000a000000004000800088404000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
