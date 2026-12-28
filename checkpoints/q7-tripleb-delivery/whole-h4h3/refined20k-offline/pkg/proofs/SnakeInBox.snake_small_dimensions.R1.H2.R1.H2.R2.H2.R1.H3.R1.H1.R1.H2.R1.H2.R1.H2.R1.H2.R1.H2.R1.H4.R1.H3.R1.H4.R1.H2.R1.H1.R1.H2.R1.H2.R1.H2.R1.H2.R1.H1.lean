import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x117197) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18bf102ae)) (leaf 0x1822c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xce19431823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1662ac51883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a432829) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bd)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b88f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1101a1) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b5)) (leaf 0x1e22c457831)) (.fork (leaf 0x10915d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10f18d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1887092ac)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19426845)) (.fork (leaf 0x1622bc558a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c437869) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d88d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x18ff1862e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x107131) (leaf 0x10d1df)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842c851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x16626c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x10c175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d459895)) (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15629c51883) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x118a2f)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5b036)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15787e)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ca19431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1151c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xee1d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18c7112ae)) (leaf 0x1822c457831)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x102131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d459895)) (.fork (leaf 0x1021842e851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x102a03) (leaf 0x106605408))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bf)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x10116f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61cc3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b7)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x11218d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc558a7) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x188f0a2ac)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1181df)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722d452895)) (.fork (leaf 0xd619c32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718a3)) (.fork (leaf 0x11018f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1a432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x10e1a1) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x16a2b452825) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1101df)) (.fork (leaf 0x13a2344580d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842c821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ca31452865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x1be2844f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a232463889)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842f851) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2bb)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5d03a)) (.fork (leaf 0x1131a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1578fe)) (leaf 0x1622bc54831)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xce19431843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b44682d) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1101b9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea6188830b03090e960d588390eb21d521cfc77710050e560d587590f361d521c7c27917a209ca1c6c3db07ae06221c4c8ad11662e021aeca3f1482061a1a7c45d0af50d362cd856e865726b4195434b93ea27b45c04349870a0e1c0c2432d82ea25d4195c9b103150ca64068c1d100d0c9e5b6859d013608b2191cb29162e15da190c59d0add0c6e4778315951e2972183c56f060b0e041bf818482eb2dcc4b8817512e90c0e1bb837503090c061af836503110bfe812903484cb099473542fd84ca39a217dc2651ccd0be61328e6485ef099473141c5838a35ea178c1c51af10b960e28d7685c707146ba42dd838a35ca0ebc1d71ad90b5e0eb8d6a85a3075c6b442cb83ae359a164c1d71ac907660ec8d4e858f07646a642c583b2352a161c1d91a910b060ec8d46857b002c69f42bb84aa33a215cc25519cd0ade12a8ce4856b095467142b383d2331a109c213196d0ac61098cb4844f089c654425f844e329a0eecc9904be077464542ad84be321a155cb610ed90a9e5b2867a854b2d84312415f96be057a050cb6301410a861be81848537149c14bc77510150a56398873317010a3e4768a8f12410a360d2866512a61962145ce7d1cfe0a1617b8b7084cb397c0008e6084b301fc03c422f948629140c34029866200a419c41ef96d21f4c60087d083d732fc66081e78cde2daa04fc09f16d907666a181ab1a89075e6b087791ac5071e6a88bbd1aa5067e6be8d7f033e1e5c5b441c59ade06cc6b840f99a5e34b45db8d028017002c6948d168017099407c825519d6093c66e822f199a084c65e81d7038e07640f381eb038a002c81990311899002e0058c5a838b071463441eb83d631ca0f3c1e7190107660ec8c90838f071c65041d783de32ba07cc255049e07a4109822719fe34046778ce919b2336c6688cc9196e32a412c81dd03ae32246458c8518f203e463b42599932325412c426584aa093c0f48d131a2a340c1308cfb19d2336c6638cbf17423302130cd0319da2ebc677425f84be31d40c98c7684bf075c63c42598e062d9a12accdf035a3382127c1e9045e332a0f4c24f04aa07a40ee81d71936327464a8c891916321463c80f718ed09561138caa849f084c65c422f845e089c0f78cac845f084c65d42279946000c65242139962069465941ef838e07a464f41c783b2071c64741d983ce076463f41e783d6079c63841eb83d607bc818902f189507be0058c5883d7071463341e9838e077464641c783b2071c63e41d983ce076463741e783ce07a4817902d189107a60058c5683cf071463241dd838e075c63d41c783b2071c63641d983b20774816902b188d07760058c5483b3071463141d7838e31ac0eb81d92052409c62141d9801631420ebc1c518bd071e0e381d7205640a462241d78016314a0e3cc61038b2d8c62e400b96be313a004c00917fe002a0dec00917fa002a0dcc00917f6002a0dbc00917f2002a0dac00917e2002a003c00917aa002a002c0051722001a0d9c005171e001a0d6c005171a001a001c0051716001a000c0011712000a0d5c001170e000a0d2c001170a000a0c9c0011706000a0c5cb6516c22df20c4cb6316be2dea0c3cb6116ca2de20c2cb5f16c62dda0c1cb530015060659e800a82ff2884005417d943e002a0bdc91f000d05e648e800682ef24640034175922e001a0b5c913000d058e488800682bb243c0034159921a001a0a7c8db0005053646c800282971e2c00341498f12001a0a3c787000d050e3c1800682831e04003413f8efe001a09ec77d000d04ee3bd800682731d4400141378e9e000a09ac74d000504ce3a5800282631a54003412f8d26001a096c691000d04ae347800682531a3400341278d16001a092c689000d048e343800682431a14003411f8d06001a08ec6570005046e32a80028233194c00141178ca2000a08ac64f0005044e32580068223191c003410f8c8a001a085c643000d041631f8006820318f400340ff8c12000a07ec605000503e6301800281ef180400140f5800e17fc00240ed800e17f400240e5800e17ec00240dd800e17e400240db800e17dc00240d9800e17d400240d7800617cc00040d5800617c400040d3800617bc00040d1800617b400040cb800617ac00040c7800617a400040c38bbe0022060c5dd001102fe2ed8008817b175c00440bb8b6a002205cc5af001102de2d68008816b16a400440b38a7a0022058c53b001102be29b8008815b115400440ab88a60022054c44f0011029e1818004814b0c04002409d85fe001204cc2c90001025e163800081270b14000409185760022045c2b70011021e1598008810b0ac4004407d8316001203bc187000901d60c2800480e7060c002407183020012036c17f000901ae0be800480d305ec002406782f20012032c14f0001018e0a6800080c30524000405f828e000202ec0b70009016e058800480b302bc00240578156001202ac0a9000901460538004809f01dc000404b80ea0002024c073000100be0388000805b01b4002402b80d20012014c0670009009e0318004804b00b40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc82147c005051d178635f8833051917162908009087217142f045d98dca302437545bd93c230544f444ff882606f427f85bd0bb119f62bc8bd10ae50e9652083a48cf721945b5467990c62daa339c00711ad0eae1d58b728cdf000446e41b7836e2bea32dc1b91685195e00289208cab06f42ec465392e62dca050c09f01410b3600082cc854f027c153465192ea2dca0dac1b51445193e0d58150875b0eb45b943af875e2dca1d9c3b316e511660da845887630ec45b9464d83661e32325c1a500f100c60c9803086130014184418d836606320e9c1d316d107360e68b6880df000c03741c983922da20e7c1cf16d107460e88b688c9306ac3aa423184622db2119c23316d90afe00382be846b08d45b6435386a62dc2323c7d316d119163e68b688c8706f45a7435b86b62dc21a8c35116e119060048b548c7f21845b5463d8e3a2d9a31dc1a50cb118e63908b668c5f1c5c5b3462d8e3e2d9a313c71b16cd132600485e0898f131c2648b7e858b2b7428e8a5a844f0b141138d371a5a34bc3958b668c4b33b435e8cee844f089c68b41cb83962da230cc8a30cda1b9a308c9df18622792306cdb1103236ca2e3c0090b8e1782305c811052d1826194813d102a062a303cac118662ae22edc5db192d089e1138d208b6f16dc7fc46058b6e3fda0f5c1eb198516b62d68cd28c0700fc01683328c0314a428d8b7e8bff3f545788fd68bfb3b3c1b38ed08bf706b433589c90d2d17e679089b31e4517de4fd84a913c224a40c3414f93c2053c270409d8662027419945f5904e08340c585f3800a06222f8ce45053e390a2f7ce171be637ea2f6c9f913e60c3c19845278a4e2dc22f5c339172a0cd22f4c2df0755179e1a4857a8bcb2db42d180950b65178e0b88b6c86970d2c4f245df8a4a065427945dd8f361e8c0c3429f853e2db21abc28104e10b1e1408271044708941118184857b18dc15cc35716e10ace3d987b5030d09860c9860c84ab1ebc3d38186849f2dac4348c1b10c907a65b58b1503b31d7443041d792a6253c0c341c787b20f545bf41c593c630dc4ef400b838e0b1c0e281d70426357c0ec82b90566002c0f4824f04aa34fc6a08261057a33bc69786c319810af66638cdb057a33bc6978cd10dde2d9a15ecce919ae339c67e8d0f1a2e3492159c2b319ee0af407c8d0a85730af407c82b91a1e349c0058d40858f067c6c441c79b3a366c1638d8b038e3632163c2131ab60b5c17882b7833e361a109c2c7056e089c69382130572344215bcd3d044e348468b422784263434685826103ba33ca109c1dd056633e20eec2b70bba177c10982270bb607722efc1eb198917762d68cd48bb72d9c64a86371925175e72880071ca5175674580051d19174e74c89311d3517067ad84411eb916e62dc8fcb15c23f322dccb691f9614547e645b79fea14747f945b5a02a06f480b42bba03a002480f42b9856633f415d85ad049e3362159c2b90b6a07ac15945b58b5a335a2d9c22d16d916c65b58b150b5f1d9443045ad999e027c66845ab9a5a34bc39f8739031516a65b9836b05a60eca2d3c1ad03110c7e176831f0599038e01080e28b13186c3ea45878eea20222b0c86716d5157e34d86130c19156e4ac86630cb115663bc809f045915565b385190aa71a6434d8186873f0e7c0c345518cd206944ac86710891151e5b58b1710c5150652f8c2d14c114fe4b78b728a7b217c5b5413d900604f4403453b96da08d41168095031208fc11c8b7e8a7302540c442a186f20a8211bc23716d914de55d8c25158514ce46087168a632da40ce85030399148e5178a31030d05063e78b68827704ec0a088048a3b2c9c5b5451996ce1c6c09085118e4a062a286c41513f21ba2285c0c501920612283c47508e60612282cb7108820d6a280cb7312ea30b44bb412196ce1c6c090871689ef0c0419944f184e209ec5e9889889c325c45b944df8b0a118c2bd44db8e761cf45c044d395222a345458a8f03161cd439b8b8089a33eac5498fac899f270c4e4818a899b270c4df89c9031620845c044c583220e3a223c36d088d091e70382471c110efe4b383be8983248c0c344a992ca12a225fcffb0b4a3ff225ec777030d12a649189e0894b1a7c4f544a38d4a259c4f0449d90163014404449b947628e40c3435586aa2dc2244ca0f091112666db8dcc892f1c9c3948454892b1bdc38386e8892725e45b9448991922d5214dc5250535121e7ef81b71fc112165e6827089030a6421343dd9e420f74791447f9f563eb45508aa3031511e61b6857488ef1e5455f44679de63c22232cf69036a3daa22dcfff08b5117e5f38576886f10dc804445b886e401a22bca8d15162e02220c44116e10e963c78777074911565988b2b1701114e46088cb084e2db2228c71d180a1c7a227cb690f9e05043e6444d94fe310454144498d321962223c5850ae511163b0818a888720c43aa443f8d56279221dc813102e2e0221bd0030372401221ac83f107a061a20bc963082d10c65b388c10d3a1c5a217c79f158110a635286e2884f086c13744238f2a2b1220bc961030d104609681430315100e4018c1f10090fd63718c0f0dc10fce5b487cd183e1f2a1f8cb2d16662e0211ece07047a38221e1c8f11626296a196c32d16e50efe4b28186877b249c55e435986b22dc21dac6ab0dc5) (ReplayFast.packedGroup 6 0xadc22d82f08f7f2bcc32047bd9bca37ea3ddc6610c7509d61378bc504e91ee630e87250dd11ede5678a250ed51ed65b387230cea18f23d6cb7311e22c9427047a58cee18ea3d1c51709e51e8639284108f3b19b445886e28f371e543d8835716d10a4e332867884ff09fc149838e8f2f09fc14882748f0722a43c141138226044437245618c7e04a42b0478f8e46199c373476b8ea21daa3c6c50316d21d945708a6085c323cc1708b728f1727c44fe84568f13140c02083308f0f08c45df82328ea7086c3a9478591421e0e3c888988f032da40e68bbb03a51dfe30a82608efb1ea43d28186833306640c2477b813e18ba3b9c8bd118e115a3b7c33317b20cda398cb7311e21cc23b6c6690e461b9a3b5ca6314c223b43b4c76303151d9e530817714b51d7e5148a2b030d1d6e473866e8eab22843cf88988ea7033439d4751951e2a440c5423796da08d45d482368e9f1e7c5688ac48e9b0b4c16642f385e60b323a5c0390e811d260fa81f907191d1e0b7864e8e8b11c423781848e8707d40fc81888e830b7c28783308e7f11ac39ec5850af51cee14c8281032209ea358c6b10c751ce649789de8e6f27e42108b728e6b3cbc79883dd0e673c5477b8f008e632dcc4f984e08b5b3ebc2d647219f163e8238fcf8b1f390be67be8f5105f11b5e7938f3a8d870b2c78b46c19dfa3c5a356cefd1e211a9e76a8eea85170a2c75f46a39d563afa2ebceab1d89174e2eb85d28d33383471146979c1a38a234acde11bed1a4e6f08dfc85bb0b746e646919b6e374a0cfc19f1b511a3e6c88da88d1b067c6d145f19b22368a2e0c5c10be21b0c7bf45c18b823e322f8c5f105f21b047a945f18baa1ab479e45d585ee1a9c79442f785961a8c78942cb85961a6477f42cb85621a5c77642b1856217c476b42b185161754760428b85160ac416582f71ce90a2e1458eac85631a2c15886951c751a2e33f86931c4919fe33f86911c1d19fe33f868f1bf119fe33f868d1bc519fe16e868b1b9d0b7616482dd1b710b260cf82c91b4909660d28013060609620cfc2c1033e364a2fac441142501e60d280c500fe086403c45b9903e08142fa44438f4a28ac0d587770eba110a224c9630cc2069441d8677089116de57b876e8b6b2cec4224535968e285a225cb4710fd0abe5a3867e81130abc04440a38896028a10ac535042907760ee86d684bf077468e825f0b7234d2160c1dd058216d468f4487890e16da364c6c90b6d1b4624386d08e3b1b24368471b9f523eea38ccfa71f751c5e7d48fb88e2b3e9c7dc47139f0a3e62388cf851f2d1c3e7a382fc8e1b3c7c79a47079e3a3cd2382cf1f1e651c0e78e8f328e033bcc78546ff9dea3c2a37dcecb1dc11bd67668ee08de73b3477146f185ca3ada132ce2f04c91bbe71882648dc3380c70c46df9c0a386a36ecdd71bd91b6e6ec8dee8017002c6e246d98016370a36bcd1d0581077636b81dd19e91b5e6788d088577403415d42f1a0160aea16bd00d20210ade80590108427084c6d642ad842636aa005c213001636ba113c2ad1b29084e36b82b705e20b5c11382131ab91b5e1568d988dab0ab46cb42bba01e0aea21bd001086d16de7f885b68da33fbc2db46059fda1812367cfeb0c09121e7e484868d933f1c24345db9f8a176a363cfc30bb516b67e085ac8d8b3efc2d645c18d863dea17ecf5905f90bee7ab82fa88cb3d5423285c11ec511962328f708d871b043618f4f0b823d7a361c4651ed91b0679c86ad9e4a1a9e78786a39df61a6677486979da617c675e85d585163aa2172ce7b05c90b8e73c82e285a339dc16845d39ce60b2a145c2f70ba61754738828b1d0117562ea8e8e8ba7174c74e42659c820992161ce3f05850ad671e82b48baf38e415842f78d2a0bdc2eb8e370be2391a2ebc5d71ca91a5671086939c161a466fa868f9bbe1a366e5868b9b6a0b766d082c9833e363a160cd3304bd067e2dc819f05ba0b246aa8d310581067e0cf8d808b73346c2daccf11a0907ae64281ea85ff320c0f542bb85fe0aec2da901a85770aec81142ff85fe16e42da90188b730aec8104487890e3f742dc8fd2890f121c7f345db8bb63f6c2dc8fd08bb7121c7f245ad8b5a3f642dc8fce8b5b121c7f142fd85fa17047b342fd88ca3dd217dc2fb0b823d9217dc4651ee50be617c85c11ec10be62328f6e85cb0b9417c828b1d110be62ea8e9685cb174c75242e385c60b941458e8685cb175474a42e38ba63a8a168c2d105c60a2c74242e38baa3a4a168c5d31d410b2e16582d105163a0a168c5d51d210b2e2e98e9e84cb099416585f11c9d0b2e2eb8e5c85870bf416185f11c990b0e2eb8e5a856b0bec15a85f11c950ad62eb8e5885630be415885f11c910ac62eb8e56855b0ab417282271ab20b42156c19f1b09097e12f82e305960b0c6ab425f833e360a0f5c2b50b5a07ac158825f055a176a344c76b16d51a1e51a875d10721922266c9c709990c1e2cc83068d0b1674183465f833a0d5a32ccb730cd226f44ba4587834a197c32c44619022161a18fc001063d05460d5846102ae05422c4cb69102a1622341cb6915a21da43e9455b834a156a340c1a50d32156a2afc36d0b0a111c5e8857889b7064c2af44d3834a026c03c448995162a3426d84d28013002424444b5834a1122116cb6d096a12e411643838706))) (q (ReplayFast.packedGroup 6 0x208a510c931067222b45b841498292062a50fc8d116cd23167c38f8f1f4a1c6c38e8437111a116c36788c50d8d24a650a89e113ee24a250ecb1f0c85286e3af88e30cdd286629188e90cdd1b5e36b82f8942b255450a4a17838a28561b68b72856724b4159492986da2dca260c9290981284e2b88be90aed28165b481d3173207424fac7a715de28ec56049ef936e061c49689de93db065c0cd818493d32bbc12a8ab893a71d945688a5a939f029c0c449399bf63842461cb690c3e230a357c6af127127364f48c1113bd213658b884c939721345b949bb845e24b433749b9848e08f45bf49b792b6257c0c3437586ea26d6169830b05dd26c658a88ce89bf0db42ce84de935309dc5d6826e934f289c3a88a848c23283430842b996e20ae45ee835488a311445b348a792a2229a3c9c1850a1600c2309c7930c2609824d1c951134327dc4f044db8f26136a4cece0710ea38224cdcb69050207324cac33517ae0cca2f4c4fb09ed082e39b89f70bd22dca103c20704162dfa20dc41b16fd180e39b809d813a180c0c449898e6e27924c2c8fd1f252606334818a92fb1a2452c49798ef2193a4bbc5270a3e2cd45434975879a2f741e543ad96e60ecc5cf83ac92e705bc2d94131920e04c24b8c28505ea25be5438c1d1501161e5b9811f0b0d25ae451866d0dc5258e5b485031285258652e8c1914c525664e4875112af000c1f38188928701040e544f7861e13da4a0c9c3031524f6483866e92772c54584493993f627823adc9230eb524ce496843492430efc584491b92362daa48fca27166a2c2248ec689039d246e41a85b08987056c261849e8f4b1acc3d2421d843a2db227ac4f50f45246610d8320922f36c46d98205041a0622288c7230a2124560e580710399244e4fd89e292230b6419c490f96d21d945688644921b23043c2490b853e18f2448c0390336072a422c1b303151f065b988450ca517fe2ff8fa50e3623143e0488f8bfe1f02364c5ff0d911c3e447870e85f3224444782f88b5b17fc2d646c58bfe1b122e0c2ff1122223c0f587cd0b823e82232c88f08c91b5617f86d48ba71f342e942d18f9a0b4233fc2ff03d619fc71442e38f9a0b8a378c7cd0de10ab617f82ac844f0bfc113419f83d60bfc0cf421385fe084a165c1eb0f9a0bfc1658f10851707ac17f87cd05150bde0f587cd05fe0bda158c1eb05fe1f341588eea8d1b07ac17f868c8d170bfc0f5868a921307ac17f867f1c450b7617f81eb05b90b2617f81eb05910b0617f81eb058103e617f81eb01f11b7600586dc8db7002c36d46c385fe1f340f586c28e3b17fc38e44878bfe121a368c5ff0da1176e2ff85da8d8f17fc363471391221c4a388c8910e210bee44782fa85fb223c7a482fc91ff22447c048fd91223e0a47dc1710c9d069e45188d88347068c0d3818491eb09dc5da82788d371a6c3d7826091cb2dcc0c388d511ca1382479c69b0f5e1dfa475c1af03620612470c5ef1bb6379246fcac7159a2e022c4cb6701ba18cc28c414196d2162430d8815028121d643c887503152376456845916fd236e5b48281033a072a46cc8c10f56226246bc6531852194246ac95712b2061a052c3e1014a06220a0cc19028121364fb884c91a700dc3b743e187c20fa45bf431986ca00f419b431386260c640c248d19a5e1cac696481996e63be41ee8818919f289c3a88a60919b06a4465c29904ed23162688fb4918722c432248bd83d60bfc164860d093122ce4fb86a913c122b61b0836316fd0bae18082eb06b5229e4f989e0914b010428781d4913b2dc42fe8edc912f10dc367845b111922562198369078d222e5678ac28db32c4c4748a5a80170bfc36c88951b3e224c445800a912b0ab4005489383fa362a448cf77147a3de217fcd510d12354a0f5c89103d6188417f489196d20bfc02281ea911f3d342108f4a911b404c15d488b844e084a443c19d1103147c27947d38c1a3632143c2870fa618fa43fc19b006921ee4e4853e8067011c019803090ef061c12a886890d7110450683d090d31adc31a826090cf237c432c9030cdd05ae0b58a84819f033c06689e090c70bd421983d090c31acc35b818690bf28b45844035806a00c2082c63d020a18ba42ec1e70cda0ec242cc72502221ba242ac7250c3a1ee4429cc070dc9213e5b988f3109b19b427048459812124a41bcad7084520be5b48add0eca0fca3b8c727115e1baa3abc18704aa1dc43ab41438c7e050c33d42ef85de0b32210c421140a2dca09fc0390061023e09f880480f7023c03d416b82d629f2416c58f0e5f15f42bd472d8e5e1cb45c0482b8b3615ea3e5c2990f95208e408818a9043027c2d948199e02097e78a8f2a83bb2dac33c8c170cf503e60ee80f904bd205e0408742902702041d847d385021f4c5b5480f9db21fee7578ec283fb36c40fe8db28ff33c841f68f228fe32da40c4874300761e023abc22f0ead1fa63ba8a850292202a3f2cf8f1f3d1f8e15b82f0899f36c44138db282630a141e841259e42133c791411f824a047c3284129826204a4328412b892604ac27047e1842e08640c247dd9c0e21d470447d5813e0f1a3e9c76516d11f4632481868eaf061c3ab86488f9f3c64797407b80f6192a3e6ce6d05c239ba3e5c1a904dd1f1e3ae81868f87191408786468f831c7436384370d9e) (q (ReplayFast.packedGroup 6 0x19ba5ddc62516ce345c46882c885830b04312c62516cd2ee66f38dfb16dd05de0ac817712dd11e62ce8478976f16741b68ad89767075c2de4bb191fe3b1a5d7c4df043924ae492892b030d2eb60c28bab81360f1a5d3cacf14c52e965fa8574931b2bbc0b5813701da03743db8b6d0b3a240c0b1821d131a08745aa8b07107624ac4f485cd174d26365d2898d06da161453a8b6710c2249c4f4811d13f627824c6cb73131a235c0eb4ba588c62e925d3c4df13192e9610e85cd12320e0c1b6898c953720c441981868a7f2dcc29f8c370ca50b0616080f911a234624c6cb7313e6124a4c1ca8108662df232dca9b12de058c32d41058656260c4c68104957f2bbc5128abe97472a0c6178a8495e71ba43738a23008a22dc0e5440d881a2bca422c3e7138621125d0c2b51c22389a2b6c56d0ace09c23eacb550f7616743ea406380c616ca5cfca331f1d2e6e4fb8b9a909b21345b9405b8756016c1d94b9b8cda25ea5cbcb730cda2e5a0a8c17102a1119647e846505fe1f340f585d51e810ad647e82b48ba723f42e942c391fa0b0a377c8fd0ddd099647e8264851723f414542b191fa0ac25cbcb73162e13825cacb7303120e3416c83b097231a7c4fd89ea908b21140c44b8f8f562304403487590ea08da173c2e705992e3620f8b72971701a403381d095432dac3368aa097130a64137481787660ebc16c8816970f15fc2c18b32807700ec106899a8cab160c32a48cd8b9a233257ac3050ae5002657a800886e30dc44aa8b72809711044358057139d0126024804b0b652e160b984ba9707012402783c680af0f4402b83c696fb103c1b4840a913b3b2444e4b7b96d2010446d4b798d3a228c44c45f98bf23c325bbc737082a107c4f0895116e513ae2ba84eb0ae52dd643a8b6a919b23345d687ca96df384c6ed869482931f0c0a4864694ff29f461d8a7e96cb23f47cd86931c22389c15a8eaf1d863b647778f011e2a3cac5198acb1f461c6c34a86990ba61a8c35386ad0dae3e447cf8fb70d8e121c21b87e308b618143628fb109a12036589891e8a4f203440586370a4e0d425b1c73713e61e224c0c98116e5208e411876503dd2d8641a890c96bf0a7c13b498193020cb257bcb73135a2bda5aec751120a2a1a5adc6bd0f312d661918b5516111ade49786b696af249c4f985bc851b20ec1464b55907220ec0c34b53884a106a453c927114d1ade35b89de96a32bbc26c8ac0969f14545688b68969b2bac600876c91fb38d445b8e32842723f41098b4b1b4d084e1098dbe969736c46d98bcb1b3d2d267738ee506e225545b94b4796d62c5431f4b4596d620d458b866d0d12228c31f4b438eca23c452cca591876296a5a0ca9116e61d44334832c967f011407e83350a2a140c55d4139823604e40c34b3d924e28945778acf15892cee52e8c2b14c12cce0fd81f716fd2ca6516843516112c9e331863a96472b0c6108ab895432dac58b88b110722a8258fcdbb0c1a2c766c6868f16d236ec6de81fd1b3e17c258dca7b1f351216066828104e712141394b1996e627e432849a183ae2682588c36d142a26845b944f989f21e8a587c25510052c365198b059e563cb42fc8f0d0d592bfe577840290232da440887610c8d18de31b8b6695f700840c24af9808a098257bc8ef0f812bce2098b7e929323544a44af18efe2d9a575c6690e461ba2572cfb10bb52b8e0d9851093bf257450689de95c32dcc1ee8ef90bae3b7c7788f051e323cbc54f89851f463ed436884370fc6116c36785db1f623e7c7c78a3310323bbc76c85fd16e11b7e36f8df31bfd2b7e2e685070add2b6653485850cf92b5658a8a5a824f1b9409386e295a7004400b82a105da10cc1e34a2188820f1c1768b708e272d9c68b862501f11c464938a208e1f1c3c38942fd85fa1c4a168c2fd0e210ad615a82d0855b0ab46df48fd84263702389c8fd0e252b2e47e8f9485cb11947938f4085c70b8c3e682e51d712a5e1718eb491ff0b8c759446588ca23fa17dcf4505f52a0606f8a968d431a845b346bd8d7a2d9a45bc8b716d51aee35d8b669437036c5404a199206286a4a4c0d51431235e06880c7125e27a241bcaef146e20da0d3c69d034d21fe219844115662d9a3d2c9470cca1e923cdc0d51291162606d85888f331eac3cd47538b9e1d4a3c6c4fb0f191ac641986650d61096600682588b1714742c5477f92561dfa1bac46f06e9136e31a84da8eb3235c5b9437d819221fa10cc21901be0df4269464990621d643cc86488107079c5af808291ef0b845b088f68d1f1b543474ac986d60f4a559c9f70d3e2792555c1ab03092aa622b8489115e1b9a553c92f125a061a552c0b116fd2a8e283857095431d6431f45b196d619b445885b0953f3d0c17d4a9d947a28dc2b8413d95de04f254cc05300612a5e0708184952b187c310833095031d443b18a5c91e71d74324477f8c6a23ca30bc6350d361dfc30b83308d3718d434d494981a225244838a1894f322b419c4a758b9e15d2415c21b105529ae2e789cc94d311a423581848e7b1cf439f84690309299e06f864a8aab061c14f82990c6a095409e85549497148c29b4a478e1e1c42522c2c905ba12640fe8d9e9487140c456899494830db477b4a3f93ee279251acf2b146723fc79f84648f0f1e1c5b64a238dce30043744823902a) (ReplayFast.packedGroup 6 0x2d243128ebb0561211e25f86d1112d210e25f8f870d823cc454f8985161a231240cc633104e2e3a3f6c6890fd91fbe2a08a5d169e0b842f547ed94ba30f44be47db95a21e7c55d47d9969e07323e0cb4f15a2250c5b4477180ba1b8234bc69705691ce65b480410d211bfe5f0832e8dc3110450683c88db7062418082cf066d1a465b481570ce7143c0e5421580e608da108c2150421196e21e84c88a5b12ec512852d1585059e0b381530c9d18be287832e897f12fc5b645f78556375436d45ef9c0217ba2f4c3cb0b8b1b9c60186ea892709145b6444790b618643718411821610421e5c63f082219ea1b7c1570e8d0c565b9894713ee1942155cdc7043a3722147cdf31bfe2382106c58506e615c20bbc37b0b3a04e20aec6270d9a098209ccba50add04767d88f151f3e3cac5cf411b8a2a171208bc03f06ca2652007c2df14d20084198400982ba3b445e08f2316da08746e381771ffa03b406e847f1f3600247f4811b0272069408e81171dce14fc2ce836d051e08342f48b6b1bb63e1c18a87f712de1e3441986dd0d12212c6c689051c3e37cc70482271e1a2dc475d85cd179a2b7c5bd86e104260c3c77c800f0022340c1328dd50e26260c5dd8de9163a3cdc24c86911bfe1a545dc8e150d2e1a6471682b50ba60b0c54b8eb105c61bd476384670e06291c5d387151d4e2b820b5c9851f4504e60b58ba9027105ae09b8aef02d50a3e23185b68273046c0bb800917822db410e8aef02d61de41e5811b02ee00245b6821d051e118c2fb8009023605dc5b6821d15de05ac14784630ef22f0409c82ab10ca061c5b8859d088e0dbc24945f78b6e2dca1e5c53f0bd225bc142890512062dc40c382550b3a0db4187819316d613ac3c68b670b0a21a418a87f7174e022c5b4899506ca2b7c0ce809b123a0f2c1188077071917a607680dd0ea116de2ce84468833022c198436f96ce064c23184fb10d217340458a130d0a17b424581af0c9d0aae1c185cc851f03d418a87f70d12215c15588430b6e211a08dcbc102ee046c3f78b6a82731ebc12a81d710c9046e1478aef02d61de40bb800916da0874002813912622ea40d2811902362dc42ce836d06de2ab43ca87b10fd61fb40d08b690b0a2b64287874b007211e45b3862f083a10644ca85c3141a11041b283630bee14ea1b7c009178204e45d48b6d12620a3c577817702ba3b447fe80ed01ba2b0432d811d1dce3aec08b8ea71be63ef4791821d1b8e03b406e847f1f3624147868b671a2e1c4c36a82131baa1b6c5688b691b1a2c746e88deb0dbe37fc47086ef0de21bec1b786250b3a04747738ebb022e06947538df31f7a3fa4791821d1b8e03b406e847f1f36111c534874b081e107c39b8f371a0625ec4688a451df22ee42338e2d0e060b0c47f8ec71dba3bc47828f191e5e2a7c17e87150e3a10dc446845b0d9e1b1c7da8fa3159628cc40c8eef1db23b0c75782b51c4e387c4198b6a86df3e1c18a85e91c5a0b0c47f8ec71dba3bc437f870306de3be408e8ee71fd238b416188ff1d8e3b747788f051e323cbc16887150e3a10dc446845b0d9e1b1c7da8fa3130a0bec40c8eef1db23b0c75782b51c4e387c4198b6a8cb725bc3a845f784b60a4401881c706820f422f4cb6b10961f6a09ccaef16460a3c7538aef02d637cc09b8fbd00123fa40ae8ed117823c8c5b6821d1b8e3ff407680dd08fe3e6c6c682270426375436d81391f0e2a3c4b78285120a240c7868ebb169216741b68b670e26218458e8dd11bd61b7c6ff88e10dde1bc437d8ab9178a1eac3f587ed0fb2046470f862f177238ac4358e2705860ad447f8eaf113a3b0c7788ed90dfe3bbc3818f071e323cbc16887150e3a10dc446845b0d9e1b1c7da8fa3130a2a7c17d8f3710320e6c53a413995de2ae4004858516da08745b4828f0b3a0db42238a7508d617dc4818b71178a04e40d287370bd229a22fbc0ed01ba25bc3a845e987521d2a2e2c50f03410a3e0bb8b6b131a05745e0828e88ef2b5c23b413991ae2f1409c811d13c106865478a62833306840cc400980122daa1b7c9f712f5092634c85d2840b062401e85e880132c1c0bb883b00122d5448189ba811718840228b6880f3026c1b78078801305dc583883b01a22f142e68bc116da08740048bcd09be1f02004cb0716da16740bb8b71107603445e285cd10722dcc5d7836d062a1fdc54786891096214442b8b6912de1e344b88a6316f6196c4828b670d52002404580450dd61dc439488de81171a243548b69033a0c3c068891d0396022c1418205061e103c219840b07a209241ec83d50b8908162fb899506ca1ce45538877158e2b34504804b0b7a1b345c082050ce52f4e0c2850b060a134a5e6c31510ae27dc4bd4673917e19ca2e2c5c50a2d2f2e02286e28a2f0c3c4568b7f0a2e0d6a03ecb69052209f411b82390122062401f81cc80db01b403e8236978f1ab436b4bc593d22ea65778aa7026e05aa3fbca8f12c105e61e78ba907a105760ae817912dd08366d88db30c1a2da41068205000a245c5b680ed01ba1fdc4828b71012a0e342ce836d12e91fde4b787508fdf2dcc336853e8fb31f646d984990be2367c3fb87ef02d52f0e70382411c1124e612287db9bb638246f289388fb31f6c3ec816a9783058c0bd896e977f10cc5b847bf941e1efa5dec187136e)))) (q (q (ReplayFast.packedGroup 6 0x2d9c0ba869f0b7a2acc3738ab7114902c627c84e909ca138c27384d9010a27dc00989510d422dc42ef89e50882229c05a89a3125e24b45578ab7156a093457780b106da2fa45b58b170cda2d640ba865116562cc40be80b3114a2d9a058c4e509d2093400980850d42268c55a892d125e138c27384d913ee25445b885210bbe229c05a8ab713ca20b45b58b170cda2d545848b6d0b4a13fc26f857b02ea1604055804501621ba227cc21b16d902ce5b886e714461ba445b88b5115e022c13b8b81066a073414f882906ce0cfc2938a6d036d02c64528b66810b021410d8b6c81530114286408586f6004c12684e309b2139c27484e501660d5c5b5866d010a2db450084e516d619b458b84e904e222dc26f8b670efe0fd447e861d12a21a7c0544085810a2db2054c1750bd102161388283116e09d404280c306ae1cbc5b380a9015602c4022833908420fd2059cb6d15de139427484e709c609340098621146e2dac3368b1701662804416859d09fe137c2bd858115e223f448d8b0915de004c3108a01162e19b457888fd09ce138c51b891b0eb2167427484e5166a2dc45008b6709f2148418f8b7f15020f8c0d5897511ca027c340491b9602077c46a48fd907220ec47240b396da093405984e509d2139c26c84e30e5e13fc1088b7083bf06ac3bb81df1501084627c85210f9a0842397c5910e5d188628f8b7089ff09f414882768027004c10d8b6c882320940db401389fe25540098411124e280412684e309d213945b68b6b0cda188420884ff12aa004c49386ae8c430d5c1388481116e2d9c310869f01ce279c2e28a1306da229428e8174914b1be428886fd0279215e79083e31e451e2634481d089ff13fc5b646218d52185437144ff89c6139448c44118822086c5b6441189ca05dc5b641df94fa0a1416641d591d2272a073c7a7134102a62068b7f067202a420540b3850602ca018c03900620d1c19a40e387ba3bda009c01304362db2060c305063d02d607987888167160427f4013849a138c26c84e709d21394009835704ea09c4061808516d622dc141866d01ce02d44fb80ab008a0fd45b340138d42038c12684e309d213944fb80b3002609f413b829116d902ce06180c1135209dc09c857716d622dc4aa851d0b0a19b437386e3049e05d4208863e8027004c0ab84e309b2139c2728a130afa160442b833500721a145b6401393ee1a8427184d909ce139405a8013116e0a0c1408b6b0cda1b8c04580aa8027139426c84e3016a18844fb86a1049a139c274827714262dac28e85850b0219b40ea80b303be215c19a85eb007e00e4579801316d92236367845a90af1f345b8462189c6136427384e508020ff42b883390afa16043e68b7081c7087412684e909ca038c13e827705222db2071c0e302ae087427184d909ce1394509857d111a0cd401c868516d90846206833881cf09d413880c3010a070414180e701570cc419a80ab1549039e3e28b6c81c7139410e84d9049a2dac33684e709d227dc07189f709ca08742718a130b02136405a8b6b0cda139c35080e7116e09f414086e301160cd43e68b7081cf1a844fb84e5043a138c509858509b202d41268b6b164a19b427384e904ee039c272821d09c6284c2c084d9016a139c274885707fa0ce419880450f3a074404387cd16e1039e0ea80b3010e077c44683350bd600fc01c8af300262db2071c35704e222dc071821d09d213941388275010a138c509858109b202d43e68b7081c70cd402283f516cd004e5b386a107061a140ba80130c9e059428880e3103e084407341d5914a07440ea86210f392236272821d09c6284c2c087cd16e102d62be849f016a15da3e6c52111591f162be85910aed18962be858116fd12fe4a38a0d1565093635584bf16d619b4451888d106a2c5c5a289f7049e18fc1268b6d0c4a0a043e2462592a227dc33688a3162e13642728b7b0c491f163e286e28c4b137c4be45d590ae1b8c4be808b081e0cc225fcb6b111a2d1433688a309b213a44fb891b0396258c5e54465859a2e0c0c242ff897e2d245b242ab8556189452242f996920aac312846483d72d2431282ab11fa0be43e681eb05fe175479d48c5897e23122ffc4bf0bfd22f615586251179223e25f888e8b832d24155862511fa1702353cb490d4d19fe31282ab0cfd1c065a4870088cf2d24233419f8c4a067a165cb490c4a0aac47e82ca85171894155828a85ef2d24155862511fa0bda346c6250d191a2e31282ab0d15242631282ab12110b7631282ab05b90b2631282c881f3189407c44998556126236ec2ab0db9002e155800b1bae37ba361cb490556189447e86c2886f12fc21b445b897e116a5d3cb491ddd2e961558dd4973f0aac6e84b0f96923bc23e4c08b0f92072a586ca5309c11eb650087ac95c30ce4210885717960cd2446cb6d111a255427184e5123122365b684e509c62dac4468ae1123a24bc54d81a716cd2b861bd89188af315e45e7857094f3144437643cb96d619b45928af7079526ee0ba83ca931b230431a8b0e92fb05d422349438eea2a445d148e1881a29e2446c4e309ca238448e888d16d924764fb86ab13c1240e210833091c3035406b8aa6912f27dc0ba488d86f6246243bc1650c9d21a6355889890b7228c4fb86ab088d215e20a8788909722dc13942b18556) (q (ReplayFast.packedGroup 6 0x14443a8808f0ec61be42a08aaf13cd077e34f8b66817b138c2728b6d017a255448c40ef9b3e077a05ecb6d0d42002427184e5123224a438986d5042617dc5d284e709c61364272800916ce2dc42ef8d9f1b4e2c7c5cf8deb0dbe0a3c3778b6d097e167405e82111c3e38ac16182e3043615dc28e891906da3bdc2748013110213445128f9b1d763c344688d171be63fa479b8f87155e249c5368ea7016a17f447f8d030df63b1c34684671dba17ec5878bb91e0a389c78c82b50e1a12d45238ba70e2a3c0439a8f15153e26147d18fb5108e176c7d88f9f1f1e28cc7958f2d0ff2190435689170d4e1a8c2e98b6b1bb603bc48488b11b19084600984e909ca138c27384d9001227dc3508b71144a177c577891d11b21eac4608aaf124e279445b88ab1152227c05a8a09141e098c22b85770a8214743448a6d03960744045881915d6062c3dc829a817b13942748b6d043a084427f8e1f00122d9c25f84e30b3a15bc1b68ef70aee1c4c36a8213174a17dc78688d11a2e37cc3508fe913ee3cdc0098f8709b2139c5b88ebb0bbe22042908d9f1f36369c2688b1f173e37ac14786df0dde38ac16182e316d6376c336813d0a023a9c05a85fd11fe340c37d8ec70d1a119c76e85fb161e2ee47828e271e320ad438684b5148e2e9c38a8f010e6a3c5454f89851f463ed436884370fc6116c36785db1f623e7c7c78a331e563cb479087f90c821ab41dc83b707c60fac48b86a70a2e1a8c05e85d306622424045879d1b190846004891d125e24b454d8b6a8343042c373400996ce1a7c009800908ca2db418f821109ca13a41398b6b0cda22dc5a384d9049e139c242824d12a22d9c5898a2d0f4223bc0d08acd158e125c584421196ce1a7c5b8831f16da11945b384d909ce13942748485001209cc45b8b6b0cda0934392827d0506004c5898a2d09c62bbc44089510a4e27dc37180450662103c500817515c6084218fc6ab08ca254418f8465106a2daa2aacb6b0cda07a2232c37b08c9151e33681d9964a076225acebb16e23a9c2fe880e88cb138c2728b6d12310f0e4fb86e2863f2dac3368b251146093c31f88a3164a19b427384d90f5627dc59e85d483bf1a342fd4143865619a4280413d8cda1eb2004c37b001103be5b58b250cda1a84127863f0f421a243b280ef049900260048b66810b124c0c4400989c603845b680090fc20c7c5b84009802600242aa87d3027a1a84070880d019a28b45b58b250cda13642748143116e22bc45a808511de29b418d8a8f0fda2abc563875d0f921a6c46a8b09092e11544ff8af2810b2dc457784e709c61a8400485550fa603844068013145a0f0c0ef813d0a222dac06681a709d213940a188b704ee1364042866d089212d2042c59d01090f0e00980090aaa1f4c09e851116d603340d384e909ca03844068143116e09dc59a85a516e2021607080df019a15545b5866d0026138c26c84e709d20c7c2198185010a0cfc14f86a1078e015c0be809f02a618e431b830106b1021651686a1010a1a241e180a8810b1a844fb83fd010a0ce20a1ca2d16d62c9433686a109c6136427384e915de2d1c12686890e4a1c8c288875114da2b345638617092e2a1c5428bbf050a1de42ce864f08c904f65b58b250cda13a42728aef0eea233c3b181431562151c451813d028e3014405480d8a3e2dc23e9c52516e102a619c80a9066915565b684e309ca246225acaef144a250c5b38511049a22dc13b8555154e1e6a0bdc677129a12d2078c17b14c503be07880ee87872b3c1e146d98ff20624320cf2107ce3c8a30bc94b101917ee24c87d3055517a6508864081df03bc0e541319e423c8c3fc8957024900262008a7d148a2394066882d0bd21a845b58b7100262d9c36c8aef09ca13a427384d900122c4c3368527086604c45b68013162628b42738aef01b603940d98a910eea286c22689a711d20a142d28b5500ae1a6c1808b3e82632544098413d96d61d8c3ba813d10120a7c0a3881f04ed04c65b386d9162619b451684d909ce04c44778865112e2d54207861682632d9c36c8b130cda2db441d8839145a087426c84e709d213945778511049a22dc424885104ee0a7c552818711d2252452e82850b3a29c41e381311006027c2fd88fc954b2d9c28886350c2e1a6c31c8421081e183c08f818a8db320ec3368b13145a13642738ab10db229b446788510a220932004cb6d107620e43368b67162628b410e8b3512861e6c00485110aaa0934310c8b704ed155614f8b67030e155431a862094fb17a45b5883910762a9a467c0db01ca1d8c4674a6d91de0682522c52516e128064a1891b95ee260243dc66910f5240e47484e091fb18cc0c548e58bd220d45b5482d8a3e2dc240fc8b70a791b665168ab10db209523dcc81f104e062a311c5110b1218cc310cc0d0c7118765538a0d13d517a61bd84e309ca24645b645279402289456788f10f72296c3b588510f1d14367038e1089f31444373413b95e605d4288408f827614f40a3808e849b1764045822b8b8a240c373412982ea04a40c542118456164c108422b88662b841088301067e0fa404a83c882fb11941e3822b0c9d02c62078174810b288c37486230395004e009821b16d9004e272824d01622dac009808509d20d5c27484e504e222dc3368b1712a227dc5b6848109be) (ReplayFast.packedGroup 6 0x143c3d88a7d067a27e45228b99034a29a45df468b8d161a7c5b3468b9d4e387c6c6822704262e946ed8de91a060b0458e8b9f051e38ac16188ff13ee2dac07f8f370bee1b7c13286f116da37cc7de89e116e23aec49885fd1d8e1bd476e8b0f0e022d9c5b48b710a1e1a6c68182c1163a2e7c3368e1f1fd23e6c7868d8d11a21a2c04586e915d61c9468b847f05562ee434a8e27056a12d45d38f071e321c3439a8a9f05fa1c5438e843705ae0aec22d86cf0d8e3ed47d18acb1466038c38d8bc08d1723445b88d0305822c745cf8de51bf62da42878e1f1fd23e6c7868d8d066a21447088e27056a12d45d38f071e321c3439a8a9f05fa345c15586950d151c6e2e986990be7381c704899d048a09042f9468b8d32174c5e080e314662b2c7d1871b09a21a2a428ce071c120914120830081ff2da470f8fe917b201045b3871310a203fc35987a7154e29145328ae116e121467538d8d044e084c5d28ddb1bd22c745cf828f1c560b0c47f8df31bca37ec2fb86df04ca1bc45b68b6b13ee21425eccb6b1d4e363411382130bee2e946ed8de90dbe387c13286f116da3fa46f98d0313ee0b0458e8b9f051e37947158dfb058623fc428869f16cd21465928a251e6e36347de89e513c22dc475d844112622ab42fe8ec714da1bd476e8b0f0e0221445d384b5056a389c7088b6f1c0e38244ce82450482000c267818909321f4c5ebc5f1173a367a144c1f705112f565658fa289cf10cc18684e6880b10141fd844f0662022c37144478d5627dc592866d114610cc18684e7088e25f437188ef081e011408d833c979f29a41064bcd91221a625e5c21b08f12f165128897158122ce4fb8ab913c222cc352849a97833a9c5b88ebb0bfa11925dfc041126217ac5b8834714fa1e4c5d7c30505992eb62678498975714442284ba980820d5c079833c834306843714b99925a0952126c66d0e4e22bc1264b65916e23d2339cb69050219ca5a4c50b06ad156e2ad83c8968b3b0c4d34b3f947a222a58fc9f3124e2782588cf211e460f8c1f58b7e8ce72da40208672961b0da40e383d083e307c46cf422f845e2c0612a860695e338ac1614ae18e6e0cf255ac3ed10212a967c38f0d1e321c3478087351e2a2a7c17e8985118a12e451982311e560eec790444f8082113a4e7c915060100b601689ce954336ec5cf433d867a0cc254acabd187a2ae253ec0c911c929e62918255158129c65a78a2d158129965a78a4a949f065c0a842a185422eb2522c5bd16cd28460988a349403038447249ff8b7236ca4f3c3811755269e76c8ba692af01044cd433d867a0cba4a4c5f10931243e02a805d12e923961888030917722ec20dc8ad08352386220834313ca1cdc2d848d58d4a268220dc41b0b6122ee05780aa91573c8479186d907d60f8c103430986be0c22452c4991bcd225e5298a4f09c1224624c869490cf0e3429c48659e423c8c3fc881090a33e6c7c384d10d19211e36288458c0a116a416cb131619207e7588ec290232724422439f84aa0e7a407c511013e18e2406ced9174e3c023f1c63310091f4e5b882e906be0d623e4cdb11b66245c0d687b88f5b22445b4468d9e1a3c1c34647a19e2a28d229cc3d1079a0ba429c479d9c4e0ad23c4c18906020c22358c4991bce37ea353c2ed078d1a6e01f836506691a3678c870d0e6a291c54f8715130a3e8c345cfb50d8e211a33ccb4f158119260c282cd85da0b3230bca251115156e04f855a8c130c3420688ad066d17ee18688e08bb3015c18045d587fa0cc22d8c33917320cda2d7c68b0ba5149e04f845081c73c0c78a8b0501c63caa144c2890399145e33d8679116e1e22274c21f06dd0306060818489cf0dec20a80cd0815136e4978a9a89b31ddc32444938cee1ac2145c28b0bfa1a9a232c6a30d4d113e20a8330872b23bc532438b96d62c942d740b19c0e124c70440138eee0e52004c1df13ee00245b4801311622daa009c01300122da42d8801316d620ec0048b69154204240588b7082132a9c4d140b196ce004c27484e509ce136451b852516d620ec41a821d162e19b40048b6915421e54577844f09b623545aa80b10c3e0e2c4338a78816302c4066841504e2042419840b1969a02c41dc831f03163014230444f802600245b48aa1154d0ee630d87250bb10ede19f83d081631b8c0588a9487172da430f8ad7089d0c865b4879515a2204218fc60b031618cc3044211917621a20a3c37b064102f614f89a8816b0dec58840b3944a1d3a009c4e509c62db410d838313ee00245b484d909ce2b443ca8b6b0cda2c944588765121e14f43e18647152a051c094838b073a15e2004c1df16da002405e895100262c4c51689f709d2139445389a313ca2adc557892f125a29b45b5866d16aa217c10d8b2b1662084418f8b6d001202f44a88013134624b44978b6b16aa139c4fb821b145a2abc5898a6d0422217c5988b2b0cda2adc4f288a7016a02cc5b3431f86ae2d9c059c4e909ca138c27384d916e2177c2208aef14122294059421196d6069c5b340f1964a23bc0788b9a817b138c2728b6d017a255448c40bd83be2dc400984e909ca138c27384d9144a177c5b58b250cda2db405e800913ee2bbc1088b6b0012228c48e892f125a2a6c46c8b66842309cc2138919116e0a045b3829f06da1e3c12681750e4a))) (q (q (ReplayFast.packedGroup 6 0x18842aa41078dd22bcc022815b08fa0cd408386d910a2290417f40f381fe15942b38b6d01fe27dc2ce80f3059a086c43f8b6b0cda2da4055850f146e2c5c5778b6715661a7c2de8a0f14120934497892d16aa217c59588df15821ec4083808b0dd22bac24a87250dfa1be4340839f02120a6401c86e30ea20dbc09a88b7030a2a0c1c78285170507a61f68650820f2dac5aa89f70b3a03cc43f866d066a02bc19f88b70faa07a408440f3926216f45b340e39a0636345b48b671a2e234415540c38e4a2042055cb71015603fc5b68b6b16d202a62e784e70cda086c5b3837b061a10cc2ce8b1715de27dc34f80e30436173c5b384e70d3e27dc336837b061a10cc2ce8a37162e2bbc20783fd109a2c640ba827511d20a7c46b8b5510be2cac59880c3169e2b34563824d092e237c05489bf076d030e51b88d716aa2d9c34f8b171586233c53c89db0aa2030a071c5b1067e0f1c02b8179013e0c040d980e30d3e27dc51b8b4f14e22b0c53687b113b61444373890b16c9038e19e808b0dd2144447789c31735030e2c4818a81572dc45b480e3008203fc51b8aef015624c45618b4f15c22912055cb6d01c603fc2ce84d11f0e3e6c05540af96d20cd443f833f00ae279c1808733122902ae3898b6716da086c5b88b6905022dac33689f710fe1a7c2de892f125a2d540558b7110fe27dc5b5866d1d4e363411382130bee2e946ed8de90dbe387c13286f11d7617f437d8b1d173e0a3c71582c311fe3b1c76e8b0f0e0237cc6f28dfb1e6e2c5c5b68f0d16d23ef405f85650ace16ec16680af16da086c5b88b690502010470f8d8d083e041c0798ef702ea14042698f0513da3c641c7870d03e20a4452385f10e2a1a2c71382b5096a2e9c78087351e2a2a7c4c28fa31f6a1b1c243843705ae0aec22d86050d8a3ec47cf8f8f14663cac79083eb117502be2d8833f068e279c3ea837d15560422055c0ab06da0e041bf850113da15b44d484ff17522d2407980c3015e144c0d585b108362a9c19f83eb0ab502ae0208aef088e01045778425083e041c079850109a60d5c13a87970f6227b40618a7105da101405544478b620cc419f8b4f0faa29e2202c3eb02f1038e7538e1f1b1a089c1098ba51bb637a468182c1163a2e7c1478e2b058623fc07f8df316d63c345778b711d7617f47638edd161e3a9c6c68227042617dc5d28de90dbe09943788ebb16e217f437d87011a060b0458e8b9f1bca37ec4fb8f3709a23e1c51b8b171f362da47de8b671a2e2acc2de88d10556283c504892f125a1a545b78b551c4e217c15a8b2b096a2e9c7838f190e1a1cd45238a9f0e2a26147d18fb50d8e121c21b82d70576116c30286c51f623e7c7c78a3301c62f042e986991c0e382443888df15821ec458b885f16622cac4678a3714da27dc3368ab30d3e144450486e7116e22bc45a8b8108ae1504344875d140a04244148551036e21640c5418f831e13a2127c7690a8103fe07f85f516d21b3c5b88aef144a2a545608b4f16d62c94512866d11461aac4fb892f125a101454d824f088e18fa07ec0fd15351b3e3d580fe8d23086c2e781388beb03fc29acb710f562da45b6859d021601045b58aef144a2a545608931169e0cd443f833f068e0df40c18197060a110c1e38aa7013e17820c1cb4f16d20a045b6821b008216743e089150602015c04a83050792017c02e823082ff2d3c570410b96d62da4451866d123a1aac4fb86e70dc624bc49689e5008a042c1528a9b0c5214d40bf87ab113105fe0bf81830dfa17d207fc0ff0b9e1a442738b708d233a9c70f8d8d044e084c5d28ddb1bd22da45b680ff0436173c3898b1d173e0a3c71582c311fe05dc2688f871a2e2d9c2fb86df04ca1bc47f48df31f362dac7868fbd1a0623441558bb90d2a389c15a8eaf113a3b2458786f30e021b3a122cb690082143c19e89f9148a2da414080410a1e167449885eb10fe0cfc1a389e706fa29a43998691177d03fe5b58b69048a03fc5b68aef116624c45b8887f0e351cce0cb819b175e27b238dc9f70cda143c2ce8aef144a2c945e28ac106da294c5cd8bed12ea0f4404d833f15b21a3601c8334848b03fc70f8b6d1fd237cc7cd8f87144a134438d80ff15de28945608b4f09a23e1c70f8fe91f363a9c6c6822704262e946ed8de91a060b0458e8b9f051e38ac16188ff1be637946fd8f370bee1b7c13286f116da2dac5b48aef1f7a2a544988b711d7617f443f869b1d8e1bec76e8b0f0e021a345d384b5056a389c7088e071c1209141208189000a1f4c5eb868a8e372da40208aef15822d3c79b8ea71b1a089c10985f7174a376c6f486df04ca1bc46ff8fbd152a24c45b88ebb0bd60cc42fe8851083e1bec70a8ef71c56119c16188ff1d8e3b74587868d174e12d415a8e271c2237ec6f28b9f163a1c4a07fcea71b1a089c10985f7174a376c6f486df1c3e09943788b6d043616747f48df31f362dac7868b691f7a1ec407f837b0b9e121409c8d031f0e2d9c68b871309a2234458e82ab173e2ee434a828f1c5a389c16182b511fe3abc44e8ec9161e1bcc38086cf96e212d41868ba71e0e3c64386873505a21c544478fb51f46261417d80e31782174c34c8e071c121f744288241026216c4795840f0e651a2e6f98e1116de2eb44ce40ff96d21ec407f868b00820a043488b710082) (ReplayFast.packedGroup 6 0x2a617a85d881230a7c1c7407d8932001449c891680af27dc3368b2511d2272c4bd836d0269001e0228b6b16d212bc5b6800700ae01f45b8405796d6015c5b8400795de001c493861680fb16641bd85cf1056218c1cd813c80af12dc2cc837b16ce12bc10d85cf06462464415851b0a5210cc186886313ce1ccc05b866d09fe103420580c30151001e5b88b69008a001c2cc804116ce024403e836d1dee363411382130bee2e946ed8de90dbe387c1328ea70de21c4c58e8b9f1bca17bc71582c311fe17f437a846716da086c1bf8b69070227b4022800700ae2d240a884af0b322dac1918a2511f61a2418d8f87135207c42f8835701921af479b84b71e1a3ef4498892f125a238475d8ec71be63b746fd8b0f0d163c147138f19056a1c3452382471fd22d645378a6103061fba048c4b70972129c25780e280fb2da4003804116ce011425b84b9094e12bc2cc8b7101c601142578b6d00ae246451b821b000e2da40208b7111ae09142cc8b6b06460a0425b8aef126224b40578b59169e29c453787b10f322d6c53089a901922384344817c80af2da400380411d4e387c6c6822704262e946ed8de90e262c745cf8de50bde38ac16188ff16ce17dc36f82650de22db410d8045096e12e425384af0b3202fc2dd8df31bf62dc412285fd00ae1bd41b685670a963bdc7f4846701c617f428d8f371c3e3ef44988ebb1d8e3b745878f0500fa2e9c25a82b51c4e042c708407d9f0e3c3478c870d148e146c7808aa50e6a3c5454f807d130a0a44462841b146602ec09d405796d2001c0208b67008a12dc25c84a7095e166407180450a562db40038245144a235c5b58b250e2636346cf85f1044e084c2fb8ba51bb637a436f8e1f04ca3a9c3788b1d173e37942f78e2b058623fc2fe86f51f0e146c5b38df31bf616ec05f8b6900820a0479b821b096e12e425785991e1a2bbc7de8931125a02bc75d8b4f1d8e29e45368edd0cca1acc3458b0f11c2389c3808179078e0ad4212809f096a3bdc31d8ba71e0a3c045aa8f191fd219f438680b7148e106c4218291047a2f0411b85d30122015c34c413b9e423caa071c5bd02fe14b202bcdb11121001e7538e1f1b1a089c1098ba51bb637a43898b1d173e37942f78e2b058623fc5b385f70dbe09943788f3716da086c02284b7095e2dac7868b6901c627dc5b88ebb0bfa3b1c37d8edd161e1c0409d8b671d76363411382130bee2e946ed8de90dbe387c1328ea70de22dc42fe86fb0e262c745cf8de50bde38ac16188ff1d8e3b745878701008a14a428d869f13ee2dac33680e31e6e2db410d84b7095e16647868b691f7a16ec2de89e510fe24c45078a0913ce1ccc6f98bb91c4e0ad425a8ba71e0e3c643868735153e0bf402b85670a9629047f48f011e2a01f412d8291045a2a9411483c907c2001a02bca09141e12dc4358057000d04ee6f98bb91c4e0ad425a8ba71e0e3c643868735153e0bf41dd836d07020dfc77b89ed1e0213fc78a85bd06da1a7c4fb89e51412283c49884af0b320c8c336865116e23cdc25b84a7027619b457783ed138e0fac1f18601037a144c34d824d1022237c5c0845706dd04ee79086e11e5602545198acb04a2143c34d87890366056c09d4251944a1a7c4fb89e5125a24bc79b8fbd1e421b84795809f146623147f48b5916aa1a0453d825102110eee5b8869f13ee086c2cc8919146e16f446b892d10fe2d643ea8a7b021209543434247896a2e9c7808f150e6a2a7c4c282470bfe381c70487dd1f1e0904508425184aa1a1a116c1510a1e2394182407d896e12e425384af045a17941dd8f211e5628cc56588c50a1e130c34d8788800f2da425c851b0a521094592842b144a14a428d84b916d2096c12882370176101428083e307ce271c300853b000e01f411c8091007e237c28789590822074a215c50107d60f8c300827d052209e2212c1c705221012208c68914c110161c883d707aa16c41b2853a876f10ac5bf40d381a62352103c2070311091e25a8ba71e021cd478a8a9f130a17fc7c78a331e562c143fc86411782245c123436f90b2104217fcacf144a2b02123cbcd0ba5088e7d58fad08fe135c26a85a6826b2fb41e840ff8f02074c3448a5a815726a41c780c9044501160228aef124e185a022cb6901fe02ac022813516e210540208aef067a1eac5384135815614d2085c23d048e106a022c0ff01562da40858b6b162e28dc41a866d114619ec31f8b710cda228c18686ab13ee216c371897d008a103c3a08331169e03c2083c03f0c5d03ce7038e09010b090404240ab96da2da407980ab16e20c342e7821b16ce16745b5866d086603fc51b8b1715de27dc0618b7d109a235c416810711d220ec53c4107978a295c3d8884b168d030e287830d089e1a7c4fb85cf06f61a6c21983fd01be038419e85b10e7a022c19f86510dd20f4402b80c281e72d9c5b6821b1d4e363411382130bee2e946ed8de90dbe387c13286f11d762dc42fe86fb01fe28dc05582451a060b0458e8b9f051e38ac16188ff1d8e3b7458787011be637946fd89f716d619b40798f3716d2143c58b8f0d15de3ef4559869f0b7a283c5048931125e24b434d824d16aa038c42f8b6f1656389c46f82b5158212d43d88ba71e0e3c643868735153e0bf40838b6b16aa1a7c37b86fd0df21a041cf81090532)) (q (ReplayFast.packedGroup 6 0x262c1e843cb81b61092103c3e7040d0bee79582fa876b2a0424043a7913e1b9a018c009006108b6460822c870f2a5c76343859e5a0bea1a4c6330ea1030628380c0868f1df43e840bf8ebe1d6c0c340ad815a02fa178c91503110ade15b82f0868716744f3407d80fa1432189c81b103a2e02177cb6b1062228c2a3424d81f217c2108cedd09cd07661bd83848187030c78040bb8322232a018c03101762bbc3d58927152900c65b48105026600c405d8aef049a07642428b6c83b31ec43038a95147a28c4498892b16e2069417789ec8177001c05d8b6b0cda228c0ec8aef0f562a545b38493154d02ee5b88031000e04145b48211082a033405d4211897e2d9a05dc30d0b620d0c1a3840b06fa0c4a018c133000e04140188aef017628b44458607124a09545b5844916cd02ee1c38b6a8063001c1a48031042228b45778b71061a1eac5388ac116d6228c3368835168e294405d8331011627dc1da438795de093409e8373124e2cfc1c3821b16d90e1e1a68b6c849b2c7c49386a50d52148c445421196262bbc48e89f70d5624bc496843f165210d45058a07165a267c59387ab14f2237c44f821080630d240038b6b16ce112401887a703e100c61a4800716d62d9c2248aef152a00c40d58aa680630d245168aef15822b1c5668b6916d60f2c5b88a71070e0c34082800716da086c09985290a3600c41778b670b3619b42f38a8113ee09d414885590a0226ac34f83a7049a0fc21e5c007097e2d9a1a4c00716ce0d241e58b6a83b32dac41881d8879723043d5849316f220c40f8434986920f2c5b84349869204cc0828b6d04360dec1a643cb8062086c5b643858b3215ba1a4c007097e2d9a103c3ed07c6081a082c4e502090cf61b681c70799094678d8f2e841336c41048db280fb37cc5b6868b00fa2dba082c1050b9d036607280d91301041600384bf16cd03c64ff8db0819727b41c7408f9f562a4c7d6408d9b621ee46d940318266001c5b48031011a2dac2b2847108de2a0413a829f147a0e9c5818b670f4a283434f81f10f6a162406580d7096e04140c588ef04a1023600384bf16cd00c65b58b6915de04cc51e8385061a173c238846f1502113c5b38007141a04cc5928b69070a173c238846f150209d414f830d094212ac2568a3d0a362f7c2948aef13ee19b434f8b6d05221624046852b141a1a7c5b485cf08e211bc5408275053e14a428d84ab0b122db4148866d13ee0c3422e8a3d0f621e9c3d78271116e0a0c1fa86e701160a94304862b0b6a0cf43368b2515de04fc0188637169e023c0788518867b1d141a481a50aea12642bf83ca811b2b0428a83870d360cf43a285750ab2140448d89b303661e24046823100b2299a227c44f0f3219e22acc5830afe17ea2a9c7630c990e165b384bf000d0bbe1c282ee8aa32dcc20f88168a970344063898c81a7031c069453581a2035450c42e38dde0b8a132c26505c514b637786f0886f099437842d7886e0b5a15bc437056d145e587870089d32c3c78344e7961e3c12156c2ad1749084e1098ba4858738b416144db9b7a2e7a26bc5a516d91356186898289871f845e9404b941a012a0eec1dd0a2d12e64ba8b70896f2d543ab403b80762da225ac6b916c1129e0728a1a894b28345104499843a21020c7c46b031d04f609e8b72880b23243df43f7969e2d420afc68902bd0e1e0cd8a00867b2d9c1c3838508020fdc4f68273067a22dc202423d847a174a244c6330c4d06d624481b508ad07660ec8b6a892f280c50e445b97462a1c59c8558888f16cc02a82348857384434b432b9be62ee2123c32b0ea2091c0c5442596ce037431142b58cfe0ad220dca0d13c9104620385d4880b022c1fa43bb8eee1a1a1d3cb17161220ec41c81f116cd0dbe24c869286270e1c1c289ed058d09465928b9a848b1a94553423d9bb62422116c635100508664938a0d094904ce099800716ce249c5068b9082672dac099800716ce112458b8a37166a2c2441c81f193ee1a7c30e413396d604ca0bdc92d0f3504ce0998b66826f0c2c1664133800e12fc1bd85cf16da16743488919043615d40038b6d0b3a12fc2e7837b0cda2c940bd813308662dc2099caef000e28944a18b69026e289400384bf07360e9c10c81f1081e06ac09983130636102c288869f141a2a042288097013e2b220f8c23d01aa091209bcaf70a2228340f8813704a20c520f8c22d01aa07c2116c55308a2264433b8b190459097e33b845084a3262c4c78a7e847b001c25f840f16d2154c1168677047a27dc50689ea848f24144778656847b24c42d88a0d08a22dc42888367135a24144778a8f0cad05ee5778007144a250c59284bf0cda2da40bd823d13f2103c58c891b03e226444c3898b131e1c9453f84510eee154a11ec66d02f608f406b8244847b289412a823d04590916553879a847b1ddc479422d84aa154c0c38635154e2afc57c8b4f067a2dc20f8c0d7154e1e6a0dec25f05f5060e2ac880282ff07445c981ce82fb027c31e4135963a2e7a02bcedb174d01162e784e6800f04d4022800716d62dc42cc8aef05ea10cc02b8b670f56069c26d8a948277066c3424135800e2dac48e892f125a2a6c0d38b6682172da414081970e71038e35f8aa681873abc5a240bf816e2dfa044c0890b1902ee4fc840f172d02be28885530dd1) (ReplayFast.packedGroup 6 0xc3c08b479b96e602043cd45d98bb22db2414c2df020d1cce39981cc903b02544ba43fb87f61cdc2de481b861e2dc240bc0b1102d0cde16c8336813b2da401c867f013a073216aca69030a0c14166c2d505990d3e2cc834e902f26745b68003178606222e3ca2513a50ca63198815065103ae14e85210b8d03a607580e907551c4e10986d50e2520463ca813486bb032401b835c8dc71e7c37147f7947224b456147ef963e3aec7538bb08fab170c28c47bf8f2a2bbc56047bb96d2064421247b78eca2b443b346018b0a11743004797853e08d2175c2eb03110d5e4f683568ebf0e2c2508b688e5f103c4c446eb94660f7479546cf8f561a322d1c7950d190a862d182a08ce32dcc35589f7114619b408c86188cbb022c37545398b3a14e20bfcb6902b607d40bf463b8cba19c431d40ef858203ba155c8bd05562da21bcc2f506f11a6658c82e1066119fe5b480391229192e5b3869f141a114220cc30f083118ae45b88a304e10ab61568db10426089c6c68d8b179236ca152c08b0549188e2a787968beb17d45b442b585ba0ad20f8c94703e10b7616e862a86bb004433f40d581aa0d722fbc835034d1696514875e8b43067434c45598a56156225bc5a116e1128618784b681db12845b840d981da036210fc471043e23ea22fc45f0add01ee1c08225018a01ea2b8c4410bed125e45c84968927253424944ad895a04d2204c21b09fd0ede1db8b0c874f007c00d861c86f3168c1e4420d81360834325434d92ce1eea173c727074d08c61c68178841b0e641e641e9861a2dc20b2c78f0f6d009e1ad802706a104660d089ba80cb100407080df00ca059408c8aa703561b3c5b8411996e619b45b5406596e227544ee8119154e06ac540806506f105963308b6a82332dc44938b6701be0b9c5b4840113aa277420483ff07fa24c40f4809f023219dc5b6821b123216742bd8ad312ea147454089ed146e2c240b285b105c20e4c27041e996e20b9c5b4840108120ff435e81e90462143c4ee863b0fde0874496892f13aa065c5b6872f16d62d543118139041a15c427f8597109e1604388423195020b541bc41e9881210044ee86bd0c760874496892f03d22db43df834c83d32bbc5b386bd081227544ed89dd0c76037c1738b6908022dc43ea87f713da204439287230ea2289454087ef043a2a1c54287790c9e1fb40ac87750a2105964ba8b6d04620d9402f81650b4a07a418042318c9e08c40a9890f0601204610e86e70c7a22dc4418b5e8fef01941bc47ef843a147457e85708fbb289c58a876a80cb0b841698b7309c22c945b5406380ca018a3eac21d09ae2c0c2b742e796da0b9c497892d0faa1fbc3ee45a58b4a193c59a816510cd1fbe5b5876516aa22c45a347dd8802102448c40a996e202a417a835a8fab037c0708ad10a0e28f4577879515811d86568868c81df03bc3b047d386020d623e8cb6d053225ca1accb7106b22e741ad47bf96aa2daa173c2e716d50c76568844485cf2dc4330866d05ce0c7406f80e10a0d0c7655389f515a10b9e496892f16e610040c381ab15020b4c18e42cf859e0b9a3dac2e107551ad607680dd15de2d72299cb670c6a1ad429947a58a062652371c6e315791e6e1ed83ae8f232b440208b6880b72da42818424805b016c01683b282832da4454879102811e5e5b5851d0a8614f443c8232834706140d1805303e51e261bd86908b6b16d45b5450596e211042828b9d06b11df656785368ed32a8430681348ad711cc23a856b16911d866cf8b691b1618344a4468d944a1a32083c365020d1d7e473893c8e3f27ec42a45ad8e3e16b23adcf2d14651d5e41a893a8e932544559473986be0ba428281c513c62dcc39b89108e6b0f5c174886a840f0fac10347338e92154238dcb7312a22132386c05d03111c0603582328deb2c544ae891e8de30a7c32b43478eee0d1a377c1e503c60d421dec3bd0dc730fc55d46e18b321d1433e46cf830a1b1616983a905991afe45b82810dc51a663d8868d95de2b02065c50b04ea0894065468b954e2eca262c28109891a1e0c283a90cff068c54c467b924e244a065c2810195195e3bc85b28c9b19b44fb86e688371a7c20d462b85821b546d38aa106550a261448b688c4720cc31d462194de3e6a0bfc17f16d10d4e5b8835317c60d6230ec9170c1a2da2304c301132908664fd895d0431181e54087e11711181628188868333066428184f28c03166c2b945ff860217ee04a890f0465171e21c85970b8d17de142835087172dac1c5883110662bbc2bc438b96d62284336838a8beb1f0c22245e791de1fda1bcc3790639176604d84e48b430d7c2d045a795a228942d345d588ce1c0a24bcadb092d174e4a883828b6b19941c545a78ec22a442a045a185d20d6a2c6cb250b19165647489d2888b1d445308a6d088905260a48a608b1b2b745a14579954e02ca2adc5a10cb515662d182f5170908e611c88ac8a8f147452d41ff83fe063228cc5950cb5143604d897489cb2db42cd81730b6512de28185de895b1a3c3068aa08957167457a435d86ba24f2250c04d06ca0ae2205c4330815126670882c2890b28f455c444f9dba145a099c009026510fe22e85990ae510964ab8b68863b0c7416642d786221a3215dc2d705750fd6451886887e3147458b857887cf37cc15a43e3850a))))) (q (q (q (ReplayFast.packedGroup 6 0x28f45138918855f166422e855e854f0c3c19f414b8ec6052c439886d11be29820f6c90111c62ef20c1cdff1c2905f649384b482432dc417a8599170604820acc9270ef905361b686e0825f2b3c2a5405d843617a202ac05500ba0f32090c4710e8a00940118350818f208431c4029805228945b3823b16d500a62fd8029050a029c04c826d04d2098c12e86bb04a604bc51e847308ea2a045b388c10f562bbc27684dd09c62cf425c80c716ce06b40908723057a2db4228817d16e2167404f87010601031e5b6859d16ce23042c4828516e2031c15e82b90ef607b40c140c78b3a15d428e85ff036601dc0c585e716da1d445b9847916d614742218961029a056447b818b11f2031c1578187054e14ca097c5fb04da098c097814716d904be2fd826d04c61aec0978b7313ee27941c18b6c825f098c13685fb0d9a2db2063c0c716d6228c54d86610ec618fa093c8a916e627dc3348a23024e04bc32e838316d907b60f685b283072d9c4608183086117ee5b385f716d505e621683d502f108c61b48230892710cc24945278cda1bb21b8c1d90dc616645b9856f13ee0dc44f244eb86020af211bc41f16e61cdc4a889e480ef01dc5c58236896311545c08b0b161100a65b3874d147a00a42588a8f12de11b411d8b6a896707144fb892f03ae2792258c4b3096105f65b6859d0b6605f2258c0290e9a28f4131825d0d762bbc4b78a8909621dd432b86fc896712cc131825d0d762a442888b6d0b3a149c2d944b380521d343bc84b315de29fa25cc37106da20fa014c02901c21d3406f8507147a08ec5b5409d85c21fb2014c74d147a2104014892d125e1e42014c7570e9a1aec2fd867b09ae029c134826304ba094c4f181c5142e1cdc4fe89f109d62dac577846d09ba13b45b68a3d0d761d3c04e88a315222a3c288877316e618f404f8029072612e204eca830ef201242d98507012a0272420cb6b0477101c0d3844304751e465b58a9b034d17ee26b8aef01921d3406280a704d2098c12e8253147a141c2178b690c2e01045b687ab080e1b3c34b89310f822dc448a879100c20c0418285fa8c2f249c30b483f95662dca217cad1085d20f608b886686130e3416c83088e8325443a047d785c20cd23c8cb4f0f8217ac030809303091d5e5b385f716d51d365b5874d0bee2d9a3a6c26d0d761b941bd836d16e60dc44fb89e48e8327dc4f2470d93e2279237fc931061e2a52226ca910eea113237ec09f17551b9648c8b6c8dc7166422f46cd92322fa422f46cb85da1d320bbc2e102ed1abe4548b6b15361d94330863e8a971e445a7854a83a301340fc81f2807f00fc0fc81cc80ef01cc03b81d08d2f2d3c2818ac08d07202c34189788cdf2bbc2bc465d8d9a1b2c28040a7814e2db22a5c6ff0a9519263ba822c8bd3166c22f40a7944a029c59a895d0eae2daa053c0a704da098c5b385e9014e09b413181468bd312fc5b9859d08bd15f62cb852f09910cde1af83368a972d3c3c8833082bb2ba45638ac0814f2dac51e80a7106220cc0ae8aa7080d150e5318c1b14bd12d64f18c3913c1057635d80a7110a2224418883308ea11cc540815c887b1d943eb415d96ce28344f78aa70c6a05744f143e79bb60f9a053c1a716cd00a619c8029014d0cae59b88c715da17a2053c17710ba029c0f383ab0a8616cc1198b8b0e19003e5b982df17ea003c027802f075503365778942813302641368263019a013c195883516d50cae09c859d16d90336066809908d211ac5408b6716e20cac534819304da098c35d843d125a2a6c5b5443d97ea02d42ba859d16d90cae23586bb107a20fc2b48b0702122a9c19585bd087a2dca249cb71061a1f4a04ccb67034e2daa012c099004a061221ecbf508c61cdc105802f14d20ea4007874b169e1b8c5b440cd819a2d9a203c7ab15de2ae2066c0cd0bee2daa066c6bb04da03342038931125224645b64407880e03321a9cadd0eca230a1a7c585069d0cfe27d88808657249c35740cd819a2dcc136826304562db210ac16904290ad620f80410e8108ae2c2836d04550ace27d852509e508ae2ce857a82af0ce4210815682ef19741154157866a022c2f586e4819b2d9c06685f716d503361368b6d019a098c0bb40cd96da033413689f704c61aec2e98ab30b7a24bc496815704c609b42e98ab313ee1aec37e861916d5055e5b588a30c9a2a6c44c86f70bc20aca009c8311476004a058c2ab1bb61a5416084ad06562dac34b82b501622674002861c819b2dc40668b4f018a032428784fb16d2055c16a81ab16d61b8c11dc833154d055e35d8b67019a143c5b4890d16d503360668b6704da098c06480c502ae284c25a8b6a82af2dc408582d4819b2dc406480c5067e03345b58b6716e2032406286bb02ae283424981c5154e06ac16a41578d762d9c1368269019a2dac5b688a102ae255458f85450b0215f45b882630192097418281ab02aa08ec2f582e109161d1c327877911822bbc46c8aff0a9620cc31b8a9b09362a9c33781c516460a142208352867f042c16a423b96da0c0404a823304760174456855b087a0cfc1e4415796d62d9c1368269019203140ab84b512322db20abcb7116d219cc0ab848b0c9105560aa8876905b0b8416f8a6284c324bc13045b596d622842da45b99b6636c47038e09016221e42dc482b8a06) (q (ReplayFast.packedGroup 6 0x1c44b143df8e860f7c1f28b328b97079c35f422d8f5208b22dac545051d03e607c8aa109b62d2c12645ad895a369c26d80ef1b1a093204cc6dd013112c600585450dbe0a3c258419f895a067a273cedf09cd13a676f84e88a2f3b7c28b45a5952e17fa2cfca971d91166647f85fe8ae723fc76442c39c260b0a2b8ce130f390ab61568dea8427084c6f44545842637aa005c21300150aae155869289c30aac34a43e78556379a160c2c10d1d0bce16086d481f303e4347423b944a08ea0f6c1ed030d0b7616e83e6802b0054179415193da054220ac0150d890ace18782b286bb19c45b542d587520b52011c6b300450b3618582cc869f0db41a74237882a08da06ac31106b9034606880d484431674110838100ed137e31b829f0c4d132614f809f0c71107620e863c86130ba4184420f81b6083a25cca0d136e27aa132c92312b6169209acd1701f21b541098b67097204d426f8deb04ca20d40d342659c3e09941478af0897308947538927106d026636f8098824f0a0409344b195e2099204cc09904c912b607c86d4844b089411382131a2e03e425684df1bd60a3c29644af85b617aa112cb71044a12bc2588d8d09721b5407c8d1689730c3c3cf893101de1aac5b586ff0fb61ffc4008a2f0f06184c54d44b189c2084c36a80f91a2d12be70f84370e26002c36f8ddb1bd108966c684b10daa084c005854516e212e40108d8b095e132428185cd0bbe141c112873b16d915160778deb0dbe0a3c2964519813e1cac32544e19bd6137c147852c89bf002c6f586de899312c436a82130016376c6f486df0a5a0a3c31f44b989621b54109800b1c3e10dc36f8ddb1bd10dae1b586ca896303e468b44af895e1b54109800b062200341ae8d9f1b4e1da46f586df051e14b2257c0f91a2d128e51b88d684072a9c5624201915608041018b1085e71d141794497959e2b5222fc5ad1089111651e8a37028d105e4a8838281af167c26440d581ae105c06a42f196d20b6428182f08087010c0208644886b2c5451387dd031630ac253442f8b9a137a1aac6bd0d5609ba1a4c37b14e90c5e54d85b480af015c75d86a285d70aa41a8429396da086a080c253020218b2136c18500721a1a120ca070e1906de54581b6831b09040c64269862e172c27942638042102a12fc30f03520aca12ec25f16cd05463f081510309094e42986e8842b135c59a845e841f03d45ba41ef96d22b440f741db9d762dc42fe86fa8333083c1f0414196e6002417084e0824f067413940ef9b3e183425c4099851e2bc203bc57517ee15ca027c93103d2268a014c9fb0945008e4b3863a80431eac0118029004220d45b5402987ea2daa011c8c116cd00863d5802104da2db448c837f009e098c1c1807703b62dcc4fb80ef01320b84509851d04d200a435d8a2515de247437f80230ebe00240cc8aaf16d205044548445092e19a409386590a02142c4e28b671182283c21d8682804701dc0ed8b730042098c1368b6d0706247449780ef11d2284c28e802316d62a6c33841db84c609b401086cd16d903be131826d004203bc010826304da076c3668b6c83b7098c1368021142614745b589cb0ba62db2077cb730d9a2db203bcb670042098c1368b6d028e17dc5b5407581de1a52011ca2500522d9c5048a0f0d761b3c20388d7159a2b1c4eb892d00460bac21a84b111362daa011c0990d9e2b445128407126209a42f3842504a61f040148b6701920084220826304ba09b4509802303b61bbc3728545078216ca011ca130a3a1a2451288d715de20645b686cd0d0a2dcc0d5805f0636124c5b588750525008601087ab00ea2bbc51e826904c6094c014825d00462bbc059892d125e1e445b3402396d21a5c03b8b6711822bbc3d586ff147a2d9c2178b6d0b3a1eac5778a3d0882138c10a834916da16743bc8657064e0254283830100460d521a4c8030c6e12bc15c8301035a0d22257c6370fbe15c4541442f84762daa10ac7ab15de2e3c40586370cae0ae404a8300814f08545b6402196ce029c5b6859d147a00a4220826904c6094c12e84af16d22bbc3d586ff0d2e01dc01f842f05d2062404a80550b66018c18281db00420732257cb6711821aec57780b3125a24bc5b58a9b0f0910be22087d307ef2db404a877104650d46297851880ab2db404a8055046500fe01f8b68860f1eac5778ac485d7236420388d71265048600b801108de0c1a03acb6700ea17dc5b54075805211040538075095e048203ac26304da1b8c5b98a2500ea1d7c5b3823b16d501d613486bb04da029c13186e316e616642b78a15016a1eac5778099144a24c44fb8a130a3a00a4220825304ba01d428f867907ee10bc18387ad000e2d9c01082e1039a1fb409588190ea101d62cc82f5004e0d4401183070bc6193c25d80750bca0baa33cc5990ade28543718a130a3a2dcc4fb80b503562a9c33184e105c224bc49686af0b110a4e5b58833052519763d58b3c8cab241c5de463f826a20443b0463d850616ec28986548bff1bcc75d8ec68bf7061418286a68be30b042f845e795de1eac33c458983ae00c22a5c8ed151e150a03ec07d0f3912e66d38aa0875b2dcc0e383ac89272a9c24d8406803b2dc400e801f09250c2600f8019061112d610d80ba8247048c096845088632cd44a58b08867f0a4414e8b7e857b) (ReplayFast.packedGroup 6 0xe845c388ad08b22e522b9c0590d262da414084b516d9154602c869316d2131414c8b6c857f05ac7de857280e701cc15f454782d616b21d8c07b03110b1e28582c685472da45b9836d03220a041f085090082107413f84c505460eb40e382e10aa203fa1d7cb73083e071c03f83b1075e0b842a3469380b22db410d88cd0af90a36359828c8cb70abc7cd4459885a11622d1c76515a208c22becad10b4514be297865a823b04742be419f833e2e822c1c5bb0b0615d232dc2a30cb50a5614a818a8d070b8419d46559f7a1b1a11fc23f0471191e7da85da8c7f111c0c446238d3e19ea2ffc95d142a18022bec5db0af916b67c78fb51f3e2b942bec3250af90ef656b89270779162e18582ba8afb0c2c15b40f99e2a16b440640f781f2224c07b4573869a3ed415b86c706150e667c7839885f30bdc79682f885cb3cac172455b95961c5a1fccacb1f490f9e4c28716873326147d2438b9e363cc21b5cf190e0d0d7678c8f308017002c36f434d9fd21c72192cfe90da10c2e7f4888c860f0ea41ae40838a82020a174c655030d0aae354863e85530aa42be426d86da15ca00fc6a50699006600f8018802b0dfc00a401d803a2dc2121c3250bfd08861218b6c833f052415540239076008a0cac30b06d5035600680d4830b1a4c5b8414985820f9a07bc19f1541031e169812e8173119c38240898a1e0fe202cc05904762d9a02ccb6d0b9a2dc402c81950ab5020e34a8a6080b32da4450876515a21e7c3238a2508862bbc3f383070af2038c419878480670ba40a486bf08e611d4019850b16da086c5fb873b16d2016401981490d7e2db423984750d062dc202ccb73071500ce02c8089010601645b6821b02921afc5fb847916ce1aac0198b7081130e2c5b9408380422dc2019c1490d7e2fdc2318b6d043616741b683e50eca228c14c81a901ee11cc23a8a3d061e2b441ed876714c22a445498511061200cc5b6829902d2230406340338312000c0198751030a199c04d862280b32da40a486bf08c611cc23a8bf716e22db42ce821b053206a4010826d04f60e0404d84d304420a0c3c3897500b202e41cc858b0112020a0a4c6d5106a2c5436786e102911b5636e86d516e60e2a36ac6d506da24645b6435d86d60d720a4ca2502911b8636a86bf09422dc236ec6d50d7e2da42508b708dab173435f46cf8d7e2db41538b70816b1aac05a46cb814a2072362c64f0665093e5928a6d0ea2093a060c2d3018108e611c83008d7f2d9c11d46bb8b9e1a9a0bfc73713c903ee5b4850f095e05fc020804d06021fc407d876e8d5f110421981c48d4f10cc1868b7c8d4711c40b3427d81e609f2347c2810f810f6e04a83db12e90f061e0835885d317dc5b3404d860201340c4401d85d20072345c10f036d18be3ec80fe87c32dcc5b480410e650f7e29c83e107bd083e704820f1c0d174e5b98ef907ba2f1a2dfc36d071a25d20dbcae7158e06da2c7c041083e0b7c15a8be10c5d15862c8857a82932da445087650ac22da43cf8ad10eca1edc0a4455b85320a04010821b04f50dbe1b785d2886b015c78040719b4e01c2210cdf30b1d0c764448ab884fb1a3c1244263944a0c7207bc7f501ee18d45b340f796da03dc5b8830d0d561ff44518899043620c454d85cf00420dec2ce843304c60f945be842116e619b40eb890281ef09f407b440787ca298213ecb7316da1ff42df840716e217340d48021061e149431b8299043609ec2ad82b916ce0d841b18aef0bee069c21a88330afe160c2bc8b7f04fa2da220aca3915350f3e5b983b310520e3207bc7fd0b7e2d9c35584b313ee1be438483cf0bc203dc345401786da005c2348414880f1ff420388330f560fd2203c7fd0b7e2a9c51284068b7f20c43d983f48ab716fc2ad4085810a21f2274c9a709d11a562a1851d0f6912e649384b887572dcc20f807f07551a4e1c3865688a73abc229458f914a163a1f7c3ef0c39114e2cf845288572244215468f9bb62242341c07906b90ece5b982df0b0a0eca33cc8df158519c651588f2886b086c23c43ab96e60b7c2c283aa81eb036c07280f50869041e70f802080df1a6c03781068cd3254458446578bfa08422c7cdfb0ba50fe616f833a833336c46d9820903321872037c9310e6e0fe44f0404d83f2013403745738b1e15fc33e45279d5e15ca1e7c8a30a4d0ace23182b287930f245f483ce8c9f2db418082431159175e75885d682330464326464580d2019c0e742698a0609a22d6c5fd16e103be16080ef1b19139e6cf85ac88a7139c75d8ec286bb03540c242a78b9a086c5b582a716ce1eac41a88c116f10a9e5b585e516e6191423184170b3a0c8c01089190aee0dfc1c088eb16ce114c1538b6b08c62464322883310622a9c05a42a786ba118c18784fb054e178c3aa813309162dea322c6b916cd18fe4978af8885710ac3fd44af86be12ba2c9c8ad0669090e04a8593048608ca31ec35f05b60cd2316c8b7114209c2137c29f118209ba22cc14508b1189e2ce837b0799184e2ce87888bff06c401945e78d3e27ec4f145e5843610ba2f1c5cd08c613ca2efcb7106c210b41ad44db96e6075c28042c185822a8426d8b4b0be1174e6ed85711be622421f2c51d162a15d21cac4d70b362a1a118c18b0ea20e52038caa1112603e200cc43300320ba4118405b80b6))) (q (q (ReplayFast.packedGroup 6 0x2ed406a401f842e293a00ac83b003d0046008801489fb0e8c00444c593fa2b3432141d182e614ac0e8417d93f605f2260cbc1056111665b98b2512050986307863104c1115e4978b7313ee2a9c33184da8287050c5b943f988da0fe20eacb73164a253c0ea419f9bb6340c6c682c11bca2da40cf8b6a85472dcc4fb853f05462502134c19d04d10c865b48b6b16e62c943b28321025214f2163cb1f058e056221ec5f716cd10e6236860485ef0bdc1ee82e4805b00b404443e191620f82214c0530c0d108e34c865282a31d2c0a840f781ee025a1fcc30f0c0903ce42880f30be60b64392815687c3205430d843c859722c430f89fb05950f7e1ee82fa87a73c341ee87ce878328b40ac43bd9a062d9c68b88d109c10eee78685d2823b05ac08e40b18162133c16e43af8cda0f0a0cfcd03033e287a183cdf31a060b0468b8bbb02920c1a1cfc4210ff50ce63d383ba81eb1c7c58a876b01ea0ce42f340f59412283c38f80f513f62c542a5876b0a22035c0118253115e22d430a845716760e7c2a143ad8d3e2d9a1d3c69f16cd0e864b883c8873f239c3e340d78cce035a1b7c2490b7208f20cfc36f0c1a16e46c6819e837b3c341ee81bc87271a7c5b34353833a13f400485e2867327ec01187230982094c3ae8937126a2b52183cdfb00f90b6e2bf8560859f1a8434e87ca85732da42ee82b88597198421442c78d521a9429142b986a62da215ac7450bd10ac636086ea84a30f7412842a390f62dca144caef128504fe5b681730532166c223405383220c3402980e1027d034e34f8b1f0efe034a13fc69f114d097e506862284430be41658ef707ba0b920ffc9270cf60ef44e686a512b617720fdc5cd08c6097a0fcc213001507de27d830f05b60d7c19c40d395de249c069894f09362c020f9c67508a1079641387e280eb340c03a41379a062d9c68b813683c718dc1cf416f8ff205ba0e6c3a70261050e0a1818a823b3ed408e41c5897e2d9a03acb671a2e234403a41bb90ca1b5a0b7c6410c39054e36182fa826f234415840ff9f220fe207dcad1084503be5688795158103b626883e681af1c8c2e240d581be03845e7409785e603ba049c04114850166156828e809710e42e480d6807f22b411c81fe8063024c4988031147a00fc349805916d20a040c88b67164a24bc02080d50b9a2f442e185bb0aae158c5b68299071e1af40748a050c5e0184170850b012e2dc40228b69050206443dd8a050a2a029c4fa858901da012c25940e996e207dc0fa81e503c6193c15c404b8096141206ac0590d262da414084b516d9024e0188a3d007e01643498b69050206445b3804116da0a6410d88cd0ea612d41c785c30b76158c35e81c5088228345b8825b039a145429b405f88e611d41634031807e01643498b69050206440498bd10b8616ec0748931124e24bc5b8804101aa2c945128b6d053216741c780fb00be27e401880ff03ea07dc5b8892712621d1c0dd86c481ff0c1428581f903ea07ec0fb82ed026e1b6c052809507a610b41108b32806300fc02c86930126170c2dd80e9126224bc4938b71164a28945b68b6903220a0414c838f01f6017c4fc80d5008218bc1708153006216c418c835f068a03fc0f9816f060903ee2ce8b6900820a040c8894712aa075c0d5850b026e0b3c170862f03ee07ec0fa81f90d961d0a02fc0590126173c3498b6903220a045b68299071e1af42ce80e912622dc406a80410b76170c5e88b6713ca110450680fb169e1a3c48a8289084a096c182805f0c9e0f042d940fb96da0a6434980e91262024c4938b7101f6289401f8b2501aa2da402085bb0b862f440c8815303ee07d412d83050e8e1a240dd8a5b0c9e1f5a12dc1f903ea07ec0fb83de82a72db42ce82990d2603a4498809316e2289401f8b2501aa2da40208bd1050206440e9862f05c200c407684b701fe0c140a9805f0c7d03fe3498b6900b2024c0208b71144a00fc5928191050218bc17081d316da0a641c7859d17a204dc285815300be18fa07dc0d516d2064407d807b00e503a604985cf16ce00fc2e68a2513ee16f44a7895313d1024e02c869316d20a0425a8b6c80e7042c16a403f80b21a4c5b4828103222dcc1b68307126200fc51e80ff0b8616ec2a48927056a2dc4020841f07c20cdc3cd85150a121d0c0e9868900c209fc12d850b012603a41d68073009909fe5b9841f06da09fc0e383af0b521a1a07fc0590d262da414084b516d900fe5b9836d00b20c1c498869316d20a040c88393124e2dc4020841f032a0cdc512803f162a15341f0879b0a2a1d0c15181d301fe142c0a982e101d2013201fcb7306da0c1c4988393124e2dc43498b69056a28940ca841f0b862f440c8826d0742142c22c851d16da1d1c3448153007e296c17085b106320c041c6881288b32dcc1b6867d0b3a2db21c9c0590d262da414084b516d90c1e34983070726289c5b98b6906da0a040c885cd0a9a0f845a78536872701643498b69050212d45b64307860e28f45b9869316d20db40c88281072617342a483e1169e14da1d0c0590d262da4262829916d90e4e02c869316d20a0425a8b6c860f2dcc136869316d20db40c88a250aa203142b985cd17a2170c5b6859d0cfa2dc4183874702a614dc01fcb73083e2da4020841d06da0a040c88b4f025e00fc21282890726) (ReplayFast.packedGroup 6 0x86c4fb8a0d16e6289459280cd15ee050c05d85110cee0402087cf8709a20afa05dcb73097e2bbc3368511065a1b9c1298633079622dc307810f053e100405d827701be1ec44f68809000212f2056c9931332265c22886b50a2100fe2be8d8d1a060bcc160854511a2345c0a4800b1c3e2bc41718b690d3e02b45b989f7043604442ce803f027228540ed8ebb16e217f479b8f0d000e3e6c3368ef709a22c9409e81751d4e2ec41088df3060e119c3fd880d1e2a0d7454f82fd0e2a0d3415b830b0aa22f5451a875b0c821ab440b8bc10492376c270403f815a07545b98f8716e217f479b869f0222340c1798d8d058215140058f0d000e3e6c4688aef1dee387c68b8bbb02922bc4171811912a6095417f8ea70b32067c2298467148e00fc4068ebb0ff504666c68d0305e60b042a288d11a2e05240058e1f15e20b8c5dd84d11f0e3cdc77b813d1d4e3aec0ed8bb10422119c5238715069a0adc185855102d62a7c1ae8f15101a067c3fd40ad96d21a7c088859d000e086c5778b730cda0dec2228613069214745b8830d086627dc0ea814f027a213c0ba865102321a7c10d8aef0e4a18cc0d08253116e022c08781f107fa086c22284110b622d3c28485130b4213fc13b829d099202b4313411982321c8c3c78659023e27144578451141e276c33c414f93ba254c4f4411995de062c12787510eea2d3c541869b156a0f8a088cb73162e254451b8d8d16d2001c7cd821b0cda04443a0827f0e3627dc2208b7105c2235c027814f02ea04cc5aa84b70cd21f24138850f00de06dc6cf80bb116e04620dbcb73162e28dc33689f7029e235c5aa866904e23c3477b8e1f1a060b0417984b116e217f475d86fb0b6a2bc43f7821108ce37cc13f8ea70e82282479b88d10be210843fd880d1e2a0d7454f82fd04462dcc33687250342216412988b5115e043c22a81b68447088c4328715146a2f542a885ad1f62152436b86ad1782345c11e427196561d045048a0f13ee28dc33683390212008c00a86f7092a1b9c45a88af08aa237c12788590d1507c613887b103e104465b9866d06720dec4a88a370b3a001c5b8843313ee075446b84db030e02bc45787270dcd02be5b9866d08b22c5c0ba8339146e2bbc41d85870d02027c4ba83c7137e0a1422680af0a22062c08886e7021e06dc45a84551611001e34f800683e3100413a8299100d07661cc80b78a46158a003c57d16e6001c3368b69016e2dcc25f859b04362bbc222812103b20d24238851d150210041e5894713ee2bdc18a89811682263c4c58775151102de0038b73004f2c5c51b8449086220e40f840078d3e15f410d80270242166c5b98b6916e20bd416e89f7016e117409c801f0aee0c8c1c1837107020ea4427844113da0d6c00384ff0bbe189205bc02716d22dc405b8d8d1c3e340c17982c10a8a234468b814915e2002c17181db09a23e1c75d8f370bfa3c3477b8b73058e3a9c5d8821108ce291c6f983070ff6203478a835d153e0f9c1a682b7061615441cc8a350eb63c8479186410d5a270c40b8bc10492376c1de40b785ba0bd410d81210b360dec0ec8349061a218c2198471016e0a84540819b081613fc1ad840c804f2dcc4a88a3715de009c1d288b116462dc443f844716e20bd42cd837b078e027c00a8aa6888f1d04084864d0dee0052013cb7316e2133419c8b7312a22dc443f82f5162e2bbc013833916e6254443f82f5146e166c1bd83c7013e235c0ea8015030d009e08484b313461c6c41d8015141e2824385845705c2217c04f87090dee001c53d8b2b07720de43268027100a22d455a8825088d1336498830d1345111e18984cc82472dac33381230a790b762948446859309246ed83bc81ef0b2407b842105ba387c0198d9e898f230454d87548413082430e84c70611111e14e87d486b72dc428d836306b5100614f88c104e90ee65b6821b053213920e1c5cf0802038406f87450add07065b48ad10f2a208a0b8c8b10771059e1868b6d04ea037c54089ed02e223ec0b388f5088e070c0e086088ac31f947d88560847310741ba840f06e62db402585cf04360c342cd829f04ea037c0708a8113da1d140b888fb11ea0b6c3cb84470386070411c8332811f203405c8251011d158638c85610b811626274880d017209442c445c587ba0fe22b1c5511f6216b2262cb21098914562a88563089f113c7d885150575170628a844f057516e62a48561089e0adc28a84d11f6116b62278515056d16a67d8855681730f7405c42a396e6062c47782a2811f291c04742bf8e2a0afa047c715011d167e29384e91d761fea2c4ca47153e16222c5cbd50e320d3415d830b09a21542163c2c70efe2b3c4938953149516260b583e70ae70c942a8858a811f0d3454f82b702d61544185403f9e2a0e2c54f816b01da0d3415b830b011e154200dc01b02d200fa025c529053a012a038c4e7095a01c22b1c1eb1f2217022b0cfb70ca9155e7db85da864b3ed419244879f6a121a2a8cfb50ca915267c88f9e8a473e3c39045179d62167a28acfbd108d0d367de834c889f3ef4364436b889e0daa282c51706d5119e233836a8847113c38143f98a2e1c120a4c1490bdd015e02b8f0283c3269c78140e983c203a2145c28b16e108163ac842280bf2fdc02f41f783ee0812144c5cd07f1085e28f828881ab)) (q (ReplayFast.packedGroup 6 0x249c4fd84a9005208ba05bcb6d0436001405b834f1f3616741b6873f0456050c79b8e1f1a060bcc04b84b10b6a2bc40ed8b710bfa3c341ee8ebb16d223446c68307070e108c68b83db0d3e3a9c2cf87fb07a62a7c17e81491e6e17f400283dd1e1a367c6f98e1f1a06134419c847b0e2a04241848ef90c3a203411e8f15178228d41dd8bd50b7102de0a18f371c3e340c1798097096216d45788b6d0b3a00141b681db16e217f478683dd1d762da44688d8d060e0e1c2118d1709460f6c34f8d9f1be63e1c26883c10672291c75383bf0b3e1fec1e98a9f07ce02dc2518339077e2c541e084d11f0e3cdc5b885fd0d3e23446c68b691b3e37cc0028e1f1a0620ec011885f01e209c411e8ef9178220341dd82b103b102de5538109139a3be439a880d0c3a3c5411e8a3517820e641dd80b6829304445b4850f05be2db42ce836d083a086c0d28967002a0b544f6806f013e00e416b85bf12ea19141b0836307b2051e19f85b28287387c68182f3012e12c42da8af116da1674002836d03b62dc42fe8f0d07ba3aec5b488d11b1a0c1c1c384231a2e128c1ed821b15de367c6f981e908660064353861d01c2037c11e873d103e3e1c27484d107820ce41e98ea717820efc16880571e2a06f41f38063030e2a9c00087f70a6a13544f68b4f102e20f43518f9b02d615442d68fb10fca376c110406396da086c00286a701be0db42ce80e10e7a13447c3843303d2103c20e83dd1e1a005404f889515a60f342fd82f513da0f647cd840902d615442d68fb10fca0b943568ef907360e5c2bd85b100c60a74456413d96ce1c8c0f9409d86e610745b6821b061a103c2cd8745136a08e40b382db150227b41e58291115a087c3a8809d0b61047e1cb832e8233175c21a411188d20dfc166410f964a098a082c39f10190396512824e81b70fe42fc85048187086c2e786130186051a069cf0d146a1d6c7908f230c821ab44e188170515030e08787451f3502162e78a6b048a28fa002c00516cd002e6f98d8d1c3e0b22003c17509f100165b6857d000e173c5b980c3129e254c12a8a1512a2387c002808501b6039423f820f097e3c3479b80d30436234477b8ebb16e217f47538e1f1a060bcc6c682c10a8a002c21b86fb1a2e05245788bb10422119c5dd8b69020a2a7c17e850f16e217f475d8ea715de3bdc5b986ff1be60c1c3fd880d1e2a376c1de824917821ab43ad855b0b160d347cd82bb087e0c2c24685510d3606ec07f40c3800e173c70f8005010a06cc06d80c2820b3bdc1ae8f15101a067c3fd40c396e612fc7868ef70d3e27dc75d8b710bfa034c7538d0305e636341608545001610dc37d88d11a2e05245788bb10422119c4f0893110fe2da42878f370cda2c94280884f060e041403787fb096e2ad4432880d031214e43e78f15012a159c54f8a3506f20bf47cd858a810b036c072847f16e63aec5b885fd01a63a9c68182f31b1a0b042a2800b086e1bec5b484bf1e1a3cdc4688ef71f0e289459284a70b6a2bc45d8821108ce291c042895112d23c8c3e78a9f07ce0d3415d830b0aa20e6451a8f15060e030a042ca2516e62c9425382e101ca036c1278acd169e2a443ba81b316d21a7c4fb8b71097e19b451f89e110fe14040828a0f141224c425b814b0d36154c55a8189062602540c083a0800b001c2e78b73097e3c340698f370436387c088811912a228544a9894f04aa2da42878d8d16e217f475d8b7313ee1a7c75388d115de19b477b8a25164a2a5437f868d11ae37cc1838aa714aa293452987fb0eee19c429f880d1e2a001477b8ebb16e217f47538d0305e60b042a2800b086e1bec68b814915e22ec4108846706ba2a7c17e84d116e621246ed8e09077a09245e086ad0eb6156c2c5834d1f360aec22e843f0616120c2a8855901fe367c36b81cd03d5001632683af03421db43938511054a00144e081630c522a0c225843f091a14f434d808482332dcc00385cf097e3c3477b869f13ee3aec5b885fd01a63a9c70f8d0305e636341608545001610dc37d88d11a2e05245788bb10422119c4f0893110fe2da4088850f0b3a3cdc3368a25164a225c280884f02ea168418381050d36144457987fb096e056c406813103123c543e782fb146a02541f682fd06f225d47cd85670b15044600385cf0d3e2dcc75d8b710bfa034c7538e1f1a060bcc6c682c10a8a002c21b86fb16d212fc7868f3711a23bdc7c384d1144a2c940ea88d71be616d45788bb10422119c523811112a2254c0eb82550eee19c43ae831b0a2219344248d17060e376c70484e10ff609244068bc11e2a1ab41ae83850eb60462088cb73000e173c5128b2509a23e1c5b4869f13ee2dc42fe8ebb097e3c340698ea71e6e16ec2e1821b11a22bbc3368ef71c3e19444278a3f13c221fc0ba8105141e28244988511096e193412987c9102e22dc45a88af01162aa408f87b1155a15043448a051bb608040748d9f0221047e5048a0f16d2167410d815d0d2e2e0434d83350372271c0c0836306c225c419f83f707a20d0c29d818906fe27b45c5411987ce0e642b941119a060bcc6c682c10a8a002c21b86fb0b6a2bc45d8821108ce291c6f98b691a2e0c1c3fd880d1e2a0d7454f83e7146a0e6428a41018aa2113a003c0070af900fe2308c050c15001e34f803f16d2001c05dcb73128e) (ReplayFast.packedGroup 6 0xa45b38b6d0b3a00141b6839303220a647c3833907320efc00c8f9b0772074404f8015154e061c55c89cd0a6a1fd43f984410c722b8c433404f946e2d9c1b68b6d0b3a0f6c1c98b690cda2c5c4a887491346013c43f8735125e24b43a18b550cd209c45b6859d06da086c5b481910532143c41e81dd02d201b40ad818c80c73e1c26883e702d600761a6855106160aea00ccf8709a21582005c0ff1f0e13440768136800300141b48b6d144a07a42078e1f1a060bcc6c682c109623a9c2da8af10b3200a45b4819103fa0f747868299043616742e7848108122d9c68b80e101be0ffc46880f70202149c7c384d107ca00745b885fd06a20064211811b0016175c27483d305a201945e081e11e2a06f41f3806303222db414c835506d228940f48aef016e14dc4f48ab9169e000429a87f50fe620f426a81b3101e1f42032c41d0b9e086c2078ea708f2030c2bf81bd115a10d42d883a31df100762e78b6d0b3a086c002836900522da40c8848101c2037c08083e509a23e1c70f8d0305e6363416085b515e23a9c0fe8b6711a2345c07b852707fe28940f4840f096216641ee8f0d00ca2dc475d801d0e8a17f43fd8f9b084613a41e982d10e2a046c0058bc103c206f4061800516da173c01481910902038406f81011f0e01943a28f9b09a205ac2a885ad1f621f94496892f16aa2dc42fe84b5116e0f7478681e11e2a0b9403186ad154e155477c411b9786214440b883d0b620b8408d4029805215f2080c21b14d208aa077ca3d146e086c2db40d195de2894077402980522d9a04ec4670baa114c7908f230ff20fbc2104029813a00a44688b6d1b1a2da470f8d0305e6025c2da8af10962001418385a501a204040a58d171b3e37cc681836f1bb60ef20a5c25f097e3be479b8b711d4e114c00f8f9b0bae10d405c8251153e0bf425f8ef91e6e13042c5401f843618042ff8375003e0ddc20d83a90e6e0542080c4d11f0e00a406884bf1df23cdc70f8d0305e6025c25885b515e22da44688d8d060e169434f8d17013a2dc42fe8d9f1be600140be8ea70b3e3aec3fd880d017209445238a9f07ce0d3415d830b0aa20e641588bc106de376c1de40d180522dc418685cf000a0dcc207809d0d3e2da420e8b6d04362bbc06882df0a1e161434880d5153a16442cb827511ae0a4445687110b622ae44fd87a70971034670f8d0305e6025c2da8af116d223446c68307144a056475385271f0e00a45b885cf000a12c42d28d17013a17f45b68d9f1be60f7435380e101be376c1de836f0bae13a41fc80d116da167410d8b710b9e1a9c0e18a250d3e03346ed80df01c211e41ee81591d4e3e1c186840f141a04f468b85fd11a2367c6f98d0307463aec5e085b103c20d9c4288251048e0b4426781530185034677c843504a20b4406182fb17821b0204ec029141a1a7c251844916d2012c4f783388097173c00283730d3e283409e84a30892086459a8a3716e22db410d8aef0b3a1a9c07080df0e7a1bd458a833916aa2a9c48380d10fee29244b7804b013900a60148b66816f28dc4b2896713ba27a2014c029016e00145b888d11b1a2da470f8aef1a2e0c1c30b8d0305e6025c25885b515e216942e78f370b860db45b6859d07b62da420e821b0bfa23441ee8f0d1b1a367c6f98ea70a4e167c21183d3153e0bf40a582af0abe04447cd846b00de026c4ba83d7033208f42eb810082973a9c79b83dd1e1a367c6f98b6d1a063e1c26883e7069a0aec185855102d60e647cd8a3505ea3c540bc8209047a175c5e0805682033cdc2c58a351e2a2f040f0406f96d2143c16f8ad913da0ea401c82d70c7a045c1b08363060219fc322824b0a7500a605b85cf0d3e2bbc51b80291c3e340c1798097096216d457881db16e217f4786800507ba3aec5b488d11b1a0c1c1c384231a2e02dc25185650b9e3cdc34f8ea70b3e1fec1e98a9f05fa04040a58b690a1e0b7c0ca8b6d0b3a086c0d28967002a05244f6806f013e05542df414b82860ce2080c0b70946173c79b800506da2db45b8859d07b617f434f88d107ba3c346c68d9f1be6387c6818f8709a20ce41f383bf029602dc2518339077e2c542688f87146e173c79b800506da2db45b8859d07b617f434f88d11b1a2da46cf8df31c3e340c41d8023161203c4138823d1df22f0440683bb0562148c1cc810082972a9c08489cd1df21cd4406861d1e2a08f451a8bc107320eec09b4029924e27ec25480291601050e28782df0aca15342e7836d083a2db410d869f077e2a9c08483fb079e0ecc0ad83d507b2127c03684cb067d04de2a88523089d02de70f8d0305e6025c25885b515e22da46cf8d8d0be237cc002836d16da02dc6ed87bd00fa169410d859d02723e1c5128b710bfa23441ee8f0d1a2e0ef41b785170846050c70f8d0305e6025c25885b515e22da46cf8d8d0be237cc002836d16da02dc6ed87bd00fa16945b885fd1e1a0f7468b88d1077a0dbc28b84230436167409c8f8708f228940f486a701c2037c0ac836d16da16741ed80190c3a103c2fe8d8d16d237cc75385d709d20f4c16880c3037a20340f08ef9026e0e8c42885b082873cdc52381591e6e00141b68b6d0436167409c84d11f0e17f41ee8f0d1d4e175c27483d3153e0f9c1a682b7061615441cc8a351e2a2f040f040b789461a7c5778143016e)))) (q (q (ReplayFast.packedGroup 6 0x7545928aef0f5627dc355866d114606845b6859d00022d9c21e88d90eda15d454d81930c92141c041850c80af19b44fb800116d2140c047400796e22dac4fb8b6d0b3a2da410d800706da255402b800706da3bdc1bd8f3712aa0e0468180971b3e36342f88b6916d6376c6f987bd1c3e01f41798213051e2bc404c85a516e200041448f9b16da17340ce830f0bfa19b44fb85031e1a3e1c2688b250e6205d442781411d4e13cc29384530ad2141c1b582d7148e2d9c68b83bd06be214438a88d10f92092475d811900c63c5454f82210a8d015e00085cd061e118c1a98323109d001e68182f31bb6084c04b828f1c3e2bc46cf8d8d0be22da45b58df30f7a01f45b6821b16e200042e6850313ee19b4187808f08ea345c1de8b6711a20dbc28b8463164a13447c38473147a02642d282891f36077c2fe859d1e1a138c75d881f09d2036c0038d03012e367c6c685f116d22dac6ed8df30f7a387c03e82f304260a3c57880990b4a2db410d8b710002173428189f70cda0c3c04784751a2e0ef45b388d106de145c2fe859d033a077c23984631d76207c27480db09a23e1c51e82891f36102445b862b115e09dc540829d1e6e291c38a80a9083a02b42ba857f07460e6c0574007878619340d084c50eda00bc394872701ca3a9c5e08ab1155e2b1c02b86af1e2a12dc1c582d10e2a02dc4fb8b6d000217345b4819d03be068410d8b6711a2345c1448f9b061e2bbc70f85fd1be636346cf8f0d1a0603ac54084d5081609bc77b84130d5a0e140b580b912a211543f4800681730c9415b830b0c8e3ec43f282e51e4204940cc820f05f102de05680a90aea0e8c1ce8418815f0e7445689750676026c57d40ad964a25441388339021220ec58440a99e6e23442688f9b0bfa2db42ce8df31b3e376c5b58f0d1a063bdc4068f1507162a7c0b580a90cda27dc4a88339021221fc057850081530c9415b830b0c8e3ec43f28a3502de034a047c21b16d206742e6859d07e213cc20b857b09fa0502041c39b054501c603882ac80df1d94568879507c226c2000c00116d501b601086ba80cb00142c5865b1f0d018e3e7835d1e423c8c3fc8f15139203c4215880c809728941958b730cda228c30c81a10f1e0b9c2808729049e26bc46f4029882a0c72000c0010f562bbc54a801f925e24b454d81a716cd003e7c383dd1e1a108c52384e9001d007678a816b146a0062007c3d3009500161f3839900390006007800100522db40028b67141a018c16581ff0432007c13282b880c72d9c007800104322db4014800516d2097c00fc1910d3e1c7c10d89fb0532103c1b985cf11ea120445b80d501ae00bc5128acf0ea2306c2a18083127e172a00dcb6d060205a411f8234801f15f40028b6d0002003c2e78b6716d2018c5b880650052173c5b3801f144a033425f869f141a0b7c2dd85c304360db42db80ad08fa11ec535872f12620ecc2d883cf07b2006a032c69f13be1adc4968b550de9018e2be8ebb1d4e387c68182f31b1a0b042da8af10002003c2e78b67097e3be40148b6903fa2eec21084530a4e12c42cc819100c613447c38f3716e217f45b682991be600143fd880d017216241288a471f362a7c1dc81d107ce027c1a682bb061615441cc82b108ca192c39285f30492376c44840638002003c2e786f5107220ec4ae8aa7139a28345b3400f801e15f2025ca9f00c500960b8810e801f2db410d8005001e012c5b483ad0049012e5b6858508f100960008b67141a1124012800100962d9a012c6b713de20e437a400f800200140148b7116d22db425a8299043609d41d6800f004a3e6c70f8d0305e6363416085b515e23a9c75d8bb109a23e1c258859903fa17f45dd84210ff601b418683ff00c901b62748f37038a3be4047406596da0aa40c88409083a086c2ce84790afe22b41ac83c505da1f44214400f80522da45b88001000a1bd441c883b154e003c5538b35144a128c29b89e905d2241c524896e801f2db414c859b02e601240328b6d0532014c007406593be2d9a012cb6d04360a64295859b02e604fc1ba85e9009211c415a8025034600e40fa81bf0c11013e1ca8406801f173c5b6821b0b360dd43a2816680030004007402f93f61c7c0b2400f924e28943be400181a200a45b885fd00023cdc70f8d0305e6363416085b515e22da40fe8ea7000a2d9c4688d1701ee003c54f859f07a5003e70f8d0305e6363416084b11d4e16d4578859916e217f4786800507ba00a45b481fd16ce234468b80f70a4e108c0008f37001e1c3c1b68b6d0b3a0f6c5b4841d043617f479b8ea707ba3c3414c8ebb0ff600bc0888139031e0abc2e18f9b00de162c04d8327146a25d40b48f15071a203441483911df100be20e836d0bfa3cdc1ee8f0d1f0e018c26883e71f360d341ba82bb061615441cc8a351e2a203477c8a2515de0e4c46b802f1262039c37f402f96da0a6410d85d905ba05cc295859d032203a40d181ab0d4612cc22080a8801f00141ee80011e6e3c34753802916e22d9c75d8d0316d207f44688d8d1a2e03dc3fd85fd009e3be44068f15146a387c17982c1096216d457885991762108c3878a3706da2db410d839305322bbc25180650b0a063c2878149001e2a9c19c400f957227a43d38965028616f413a822b0e6e082c01783a9001d01962518aef146e) (q (ReplayFast.packedGroup 6 0x1044cd841d0502107c2e684f30f46065413685210156021c45681c716fe0cec21688dd028a00ac178401f80722dcc5b685e504361d942e686cd0b3a0db403c8bcb147a11cc23a801f11d60b14285862d127e20ba01cc03911e22c9402480390b1901265b480410a06236c3448acf14b100e623189f30b9a2db410d84170b7a2d9a019cef708a61fec77b80f906b900be59e87a70f5e1e644db86bd0c222d9a013caef0c2d00965aa8920801f1fec007401f8436049c0648ade80370bd40bc40159e1a0f743d0400789ce367c5b48d8b0c1a09343584001800217340008007002a17945b6400796da006c00081df043611b451e801516d6007c5b68025002a1074000801b08da001c51e80cd15de13bc0ef821b08ea2dc41878b67141a04f43a8818b1746241435a87790eee0e5459a8027000e006c51e800108da1ad45978b3716ce283426e847508e62dc4187801516d606944af825d0a0e1ca4393803911be150c2a582e1066213540bf4027954e07b40c987af0efe18d4155850706061e9403b836306c215fc19f845b009214cc213401f96d21d943ca81ef15a20f84577801f000e2d9c506813d004e1d446178b37165e013c21d8a1506e60902012c001003611b40038a3d019a2bbc27781df16d6007c10d847508e603745b383cb141a144414f88c10802232445f825d08a209dc54088b7004a001c3c5811313ca25fc0da40259746116c3bb87eb120e09840c3401b80362dac0008b7109422db45b38007002a086c10a8025074e2834013c007027a009a00dc01b00ae2da2013c007144a1ad40e0401b80022dc45128007033a0c3c28184f3042e009400a8b6d0436085435a85ab075a376c6f98d03012e1ef41798213051e3aec7cd85fd09a23e1c00d8ef903f22dac5b38d1700ea28342028511058604f412e845105c6076c046818b00060f2c38f829f0802230445f8ea7020e09dc5d88571116e195c3fd80f30b8a2034124825108ca0b44360871507be05ac0138d8d0f2a2b441f04027800e28340008a251b3e17f42688f8700363be400a8ddb16d6340c17b87e51f62155c24382bb0616257419c8aa713d61e2c4d28976804b00545b6800116e201741448b6915a228945b5800105122da43b288b1162a0c3c1f9861b1362199c031401f916a131200dc0010b9a000400a8b6d0bca2dac5b3801b0d3e27dc5a680248037001c5b384bf002a001c5b38b7116d6009c5b6821b0d760dcc5b4800101c2037c2838aa309fa09a200ac00716e6251c4fb8b6b000200540d485cd16e20acc59280d916ce1a7c25f802516d22db400085cd04360b3c0d482b316e6001c250805308e611d430389f7009500565b98b6b16ce006c00a8b68803700045b8800716ce2dcc25f85d115de2dac1448a2512862dcc592800716da27dc4a3869f123602ec3928618800f0004003801b03f62dc200dc01b04362db200dcb6b0002001c2e6804d06da2db42ce83e5057a2d9c1d380330eca22c4568802f0b8e1edc53082e1152214445b882eb07b6006c00f806e803700041878b6d05321b342c184dd0036055a026c03316d61d944588b7313ee19b4592853d074e288c0d0812d04c500ce019859d16d900ce0038033000207ec5b84033800200cc1878b7080672dac0008007006617345b6821b009a0db41f28b69096a0a0c45b829903be2dc4250852f16ce0f6c017801b10561e9401c8507064e026c0b485be809b0004026830f16e101360008b6b000e00cc2e68b6916da12d445b81a903be2dcc1d7808b0cda27dc0d0864d164a0a0c14c821b0a062894041847308ea0ed45b3876d0e56093c4a28b710a4a14bc55786af12521ce412d8055009a029c0e7408396e613cc20b8140800f000400385cc80db1e5457787b7063d018e29e8b670d3e2dac000801f025a1e340bb8a5c800f001c02bcb6d04361e542ce8b6b116200045688a250eca0f8402b8b6b002a2d9a02bcb7306da17941f28a610ea2007e5b586670a7a21bc5b3869f0f1e048c507878a802b2c944fb879515a20f845128aef116200fc34f876d0b45001e00085cd16ce340c1798ddb0426025c14781f9002a00040038b7316da1aac5b588a3043610bc32e8ea70a5a2dc45b48503061e045c2688f8706da16741ed83dd1df237cc3de8d8d1b3e3c3446885f701e60a24036801f123212647cd8f371a2e138c2cc80b10e721754229861d148e0f4c2d78715153e046408e401596ce001c77c8f0d16e60f7468180971b3e36342f88b6916d6376c6f987bd1c3e01f41798213051e2bc404c85a50baa2db41b680010bca0af42688f8716e20a247cd85fd11a2005479b8a470e2a345c1de836f0a2e08441e98a9f02d6015c19282b70616191c7d887e5146a3c544068ebb103d015e79b84d11f0e077c5b985fd07ba3be47868ebb103e203478a8a350fca3ec43238487056e117c1dd8bc1159e03d200ac001033a077c204841d04360c3c1b6859d0a0603ac21986a7081e037c070850715be1e8c16d8339038e0edc19e88ad11ba0a1404f872b002a11444e889d904a6022c199877f017d001e003805712aa0db44fb86ab16d619b445181a112d6186459281d5016a03f44dd4057800217345b6821b000e00045b8830f16da2dac02b80010d562dac5b6859d05de0084031806d003e268c4d086af0aea064c106850680c7) (ReplayFast.packedGroup 6 0x230457787ab0396109434488190636062c3dc829680531ae4577890d098e24b4014402b91ae29dc116400d800e17340028b670d72206c5b8843916d2243422188330cdd001e00287ab000e2d9c460800d15de12144968a3d11ae2a6c1fa4007806200143d5800716d22bbc0068a3d0d2e01041408b7308c613b427184ef0a62016c5b388190cba110c35c8b710056254c0eb8aa7032618d42838b8f00761ce41d8402b8d722474557892f125a2a9c1278a9b0c750036006800516e600ac512844311ae075a015cb73000a00345b388c115de1eac459892f125a2a6c1fa400f843609ac09d400d800e2da40208281000a2db410d8b7300621734281819d0a62105c5b38b7b122a1ae440d8689163e2dc4279813305c206742e684f311822dcc10d841715de1eac153859d0646289418d8009035a180c0954007800a2db410d8b7316e20084003800d0af9001e003857c801b28f426c88a115de1eac2e684ef164a02cc33780e31066178408a828709e1001e5b68b7316e200142e68aef04360a9c2ce8323144a110c0598595125e001a004c7b9100e0a6c47e4007862e061a002c0070afa2da40208281144a2bbc0048b6d0436001420f861711ae2dc4006802b0012001c51288d70f4e003a015c68d0d2e1bfc097899505a600b45b38b7100820a0420f82670056007a016c915060200b428581ab001d00b60408b67141a0a041c7810d0d3e003c39580510356137c12c8792805701fc12c85190219006e03480671409003e4db8b67141a1a7c20d89ef0da60972006c007000a2db45b88aef0c2e15f45b4841d00820a04512821b083e0034003800916da2d9c5068a2511ae086c3d38799136e1af44f289ef0da60972006c68d0d2e1bfc097899505a60d8c1b0800d067e15fc2c885770aea0ddc00f87c100c22d22004c031000e00145b38b6d04360db42ce858300f20f747868df31c3e3cdc6cf8aef00563e1c2be84d1144a2da46c682271a2e139c038824d051e12c45788b710bfa0f6c00f800f06ea0bd416e80090036082430b88d708423a9c2d285271d76108c3fd8a4709d20f4c54f8065002a20340f08ef9178200b4064850b029a06ac1cd81d710d60212016c21b06da16742c183db05ba006c104824d00820a0420f8e1f071e00b47038851137208a4284811f12e900b61248ddb1121003e0028b710bfa387c0188d9f000e15f45b48d1700e2139c1478af11b1a089c258824d15de37cc30b8ea70b323aec5d8800f00fa376c3de400980f2086c15a8121001100ae57780790b3a0db45db80ef16e20f6c0158311006e107c140850f0336163c044892708ee273a015cb6915a21efa00fca25083e27b406385a0801f3cdc7cd86171d4e163c007401796d2143c02082810216161416f841f06da005c1d589ed07521e0448a802c800b001c002857d16d1001670f80311b3e345c27380051be6007c6c6824d00fa376c3de401f800e15f2002cb73000a12fc5b34005800e00142be8b68801b26a40cb80ca800b00347c38f371e1a3bdc70f8031000e345c25684e70962367c038828f15e2169475d818508ce291c5b885fd0afa36341268df316e613440138ea70ff6203478a838b153e001451a875b1e423c8c3fc86410d5a270c30e8817178209246ed8890801b2dcc592800716e20034003857c801b2db4085800d0b76170c088850f00820a042ce821b15de2894013802b0f62066c00f825713da168437f8305098601ec04d8a5303ce08cc4ba853f00d6081c18081c9092217aa015c10b001a16ec2e181110a16143c02082810436072c48a82790922123c23e829109560c441be82d70b260d141a08301012a0fa41e4400d8b3a086c09c837f0019007e5b6821b04ae0c9c4f6400d8a16086c2ce8357070204e2004c0c906ad001e2e6800d000e118c23984750a16002420f8b6d0436049c5b4876509da13bc26e879915a218b4021833105c2171c28e8bca8013001c23984750a16118c51e800d0b9a00c45b98b2516da086c0938b690eca2dc4187879515de13bc26e859515a2171c13984270c5a1f0c2fa804305c20a7c33585ed06620c840818a1512a6134c26187930326078a003c0070b9a2db410d86cc800f2dcc00384bf16cd001e003836d0b9a24645b6400796e20c3c2e68b730012173400381b1035e0c1448c8b6c80132da40208503033a236c279868916da086c2ce8417024e284c191800905c2122c52c8aaf13ee033a003c0310f2a3bdc5b98b710bfa0c3c786800d1d4e08942e68e1f1e6e367c577800716e20c3c00685cd09f613d42f1852116da086c3e28a1313521604148833f0f9a2d4c21685eb0666234c01e868502aa07dc052814511b9001e7c385a715a22c943b28a2509a22964530831b05c22a345498a8b16da37cc10d8b670b3a26a414f832900da345c092899d035a01c40c18af10b3217545238ebb176208443e78a9f07ce007c0038ba10ff6203478a8a3507320c9415b830b0b521f947cd851f05ea29cc25d840302da13aa00fcb730cd6173410d84170082140c0938b63040a1af409489bd13ca14f45078388801b249c01c801f16e200342e68b6d043600ba006cb690a06010446d819d0502016c5b9841f0b9a0db4015846308e611d402f815f0a162d24006824302c2049c2a7855d01461e6c05085be80570c3c5b48503033a))) (q (q (ReplayFast.packedGroup 5 0x4a00acb6d16d210741b685bf12ea245400d83d507b214240a3401396d20104140850f0b1e01cc2578915040a032401a80470ada06241f68974801700c40028a3715de2c545b880070042003419c8aa7034a24bc5b68b6916ce008c0048ebb124e3a9c70f8d9f1a2e139c02c8af117623634126892d0b3a37cc2fe81350df600944988f0d00823cdc5b98ef9002e107c1b6801f013a08440078f87066e0f6c5238a9f0c3a10843fd880d002a002c1cc83bb00322f04310801305c220b43f6868e80270c6413e4009852624c45b4804105021734281819d0a62236c5578ab70ad6049c4d4868909e6032414f80730ece0022006c005067228dc00988d7077e2d9c2de89f7006200140108a37002614dc5b8800716d20a045b6859d16ce0ce446b83bf0b7a1cdc0068b1515de2a543d8868f0d1204bc1708a5d151e3aec0138ea71c3e367c68b84e700b22bc45d88f871b1a09342fe81350df637cc7868f3716e63be41b6809d05b208441ed8a470c3a205c1e98421153e1fec4068ddb002a2244005824917820eea009cb6d000e2da40ce85030b9a2dc418780050ad613cc02088db0d120a0448a853105122c540188aef146e086c5b381271352031435e80c9053e2ddc039802b0b9a001c5b48127018a2dc40648073033a102410d8503061e00142b584f30a42010446d8689146e10741b682db012622b4009402b96e625445ab8133063613dc17081ad14b22ac40044021800e2da45b88005067228dc37a821d10762a9c01588d70a6e27a4174817b05c20082015c5cd0cbe2d9c35e89de800f2dc4018800506722c545778a370f2a15f43b28ad101f6080c497892d052606940128b6d09ae2d9c01f802300561734018842f000e02f4036402b96e60a34118809f102a0ca4378849c80531cb414a4017802e2dca010cb8d025d004e3418496801f3c343e7835d0ff2190478a861d02090036097849115de1f043d88a94800f06c40d780c111d50016003800516ce08ea003cb71061e001401085cd16ce001c0068aef0d72004c48688330af100365b48281083a06745b6821b179609ec2bf8291053a19740494007801a00c45778007000a1eac5b98b670d7200ac0148b69001e28f422e846f090a1a5c4968b2508862a6c0eb8493034a18ec4f6802c801f00c4002800d16ce001c577802b00522da435c87ab16da2dcc0178031000a00345b3800715de00ac0148b6916da2dcc085800f0ce61a2401b894f12a6075c54d849b068d00de0038b73000a2d9c018800d15de00ac3d588c1116624b454d83f4805f2c9451284430d2e075c24988330c7600b40cb800e805b28945b480410502) (ReplayFast.packedGroup 3 0x22fc1b284a7156a00a424440119f0e2d3c5b4804105022bbc3478915084a1a2418d808d0f72108424e87fb0eea2c6c40681310039000e018800506720034553892f16da001c5b48b71004206945b3800b051a027c3328a3715de2c5401180091d76249c7538e1f1b3e345c273805915e22ec46c6824d125a16742fe81350df600941df829312623c3402082811e6e16840098f8714da093c046800308421fec2748505148e005477b8033101a2a7c78a801916d20a045378a7b0a82298c34482e103a6087c00881e50a16024200ccf9b02d6006451a8f211e46215c36c83eb122a006c2848513028d005e5b480730336)) (q (ReplayFast.packedGroup 2 0x249c497892d05262a9c7538ebb077e00940d286fb16da16745958b3116ce345c430802309ce093402c8af1176200240058665051a027c0018b4f159a2b1c55680171f0e003c5b480410502007c08b8014801f3bdc1028211001e119c54f8a470022065c0cd89ed060a12944ba823713ca0d2c4e1833312da) (ReplayFast.packedGroup 1 0x16d600045b88045000a000c2fb8b66800700c45778005146e387c09a8f371b3e2c5419c8b710bfa001c5b48d8d00820084786800d1262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008004000004080002000000000080000008020000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008004000004080002000000000080000008020000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008004000004080002000000000080000008020000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 77, 87, 115, 157, 175, 182, 206, 219, 229, 231, 235, 250] 0x40008a008004000004080002000000000080000008020000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
