import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1161a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x103175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239471865)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b806)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb5563234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c678c7)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd159b244)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1101f7)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb4561234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xbd5732e4)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x121812)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc4782f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbf57723a)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xce595242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1161e3)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17626c4581b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xca58d240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d86d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c336)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a804)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x17a2b45282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c54869)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x122814)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be27c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2d452895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xf61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x16a25449815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11d88a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x111195) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43d875) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4d62234)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x121892)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1141dd)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x12681c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd0d9a244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbfd782ee)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x6d05a)) (.fork (leaf 0x17a2b45288d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd259d338)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11740ff820108ae078a22ec1fd17f111661f38c0888af2acc5e385591791113e6bd81af1af910ae6da81ad1b6d107e6e1880d1b8910765598e85124e3a1a209cefd13e63bfa206cac11e520e8c79343f39e9206dc7a5423b9ea207047a94233844e30c411d83e703de3032113c23307e607f411343f387ce302a0fecbf3156e2fd40fe807d15610fc66d4824b1b4d0fbe0e88ab887db2adc524865f0e210fae084818502fd0f9e601808718090f965618a4914710f8e3e7884487bb242c4838ace87b71d0c3a082ac87b3277c5b289d887931c5c55b43c3901227ac4ee43bf9db6104476e43bd956603e40818616877722bc55e43b1958628cc5b48a388757129456143a584920fd21d1ca5d156d0e8631281608737204c40a8158872b0e7c1ce814a86f7110c2248acc86f3249c559437591622af21b9c97715810dc676d89af1db90dbe47f890502c10d961ff8af907f10d6e55d879b0ed10d6657b817c86a7339c67d433f8b421cda19ec8b915790b2e53282ca866f2ad40c08af902f50cce78881b31e250cc672483111c950c9e5328a710585021e0438ab28647386c71843199d2606c474a43139422278a16ecf3305b90c1e1c7849e859f0b3c79e42dd859e3cea16cc9a9134e2b3a169c7d915810b4619e8abe859f3cdc0da8f388593226c16442cb94e22b3a164c89902b106060c08ab4858b1cec55c42c390ea21dc56742c1867e2afa15fc86716c2219215ec161055a1f84436407d80fa165c55e42bb956a044c234817685732ae453b8732856f044c1fa42b1861e0c2c0ad417b82f62ad2157c86916be21b2156c87910e60582154c38f054f134424f42a3957e0a861a8833c8537135424f4299911e224c0ac429780ee0322149cf591ed1081e1038d948523081c6c9428f840e3642146c2071b1d0a261038d8c83af075c655428583ae32a2141c1d7194d0a060eb8ca484cf075c6514117822e3272130c1171935097608b8c9884b7045c64b4259822e32520f6c1ed18fd095e0f68c7c84a707b463d424f83da31e2126c1ed18ed091e0e28c6e8477081460e4233840a306a118c205183108b61028c16844f030c5fd41ff83fe2faa111c1ff17d108061008bdc841b08045ed41e3979a08340f18bbe842f08345dd42118c6618d456742079b1206446c5417782ee2ad2101c07700e507f65f98bf503f7165455b40878b5e021c55c41ed98e6063c63a41179922324c08ac1150cf2045c55c4115822a2ad20edcc8115ea320a0ebcc9f035632820e7c5d71575071e6308c5f186e2bc461c41c5838a313462e41c58422075c1028c1f03de30441018c0103fe2fc40fe81cf03b607b40fd81c7038a3d9c7b28b80838b07145c741c7838e2e720fdc1fb174d07b60f68bb483b7076c5e241cf839e2f520fec1fd17c5075e10281ef018607fc1008c33186a308c60e8c0d181e30145fe8beb17ba081c0f181d7177a2efc5dc8bad018a2eaa103cbcd040e2f22108c20503de030c6248c4b186e30e41078c2f183a303c5fd8bf315d22fd2107cc39186e30845778c22841b08345d48165175508360eb8bac840f18245594205982606a460a41ef8186080c5ff40c3840a081c0f781e303ae2f3c5e88bc9177a2efc5dc8bad01862eaa103c20117bd08160ff8bec8407080c10081fd17c1080e0ff8bee84032f5c0c98bd883ff2f940b88be683fb073c0f78bd2839f076c0e78bc283b707b40ed8bb283db07ec0f68ba483f707ec0fe8f651ec62dfa0fec1c5171907ee0e38b9a83df073c0f18bc0839f076c0e78bb083b707b40ed8ba283db07b40f78f631ec22df20f7c1c5171507b60e38b9883c7073c0eb8bae839f076c0e78ba083b7076c0f18f611ebe2dea0f1c1c51711076e0e38b9683af073c5cf81d703b63d747ad8b7683b707145c241d7838e2e4a0e7c1cf03ae3d7c7ae8b7883af07145c341cf972a071e5568b90838b2aa45c141c180122cb400541b780122cac00541b580122ca400541b380122c9c00541b180122c7400541af80122c1c00541ad800a2b7c00341ab800a2b7400341a9800a2b6c0034193800a2b64003419180022b5c001418f80022b54001417180022b4c001416580022b440014161955e2aac565415b955a2aa4564415995562abc563414b95522ab45624149943e002a0a3ca1d00150516400800682871ffc003413b8ffa001a098c7bd0005049634a800682471a4c00341218d1e001a08ec68d000d04663448006820f1a1c00341058c86000a081c5c5000d04062e0800681ff16f400340f98b76001a07ac5b5000d03be2b7800681db15ac00340e98ad2001a072c567000d034e2af8006818b14a400140c38a4e000a060c0070a4a001205cc0070a460012059c0070a420012058c0070a3a0012057c0030a260002056c0030a220002055c50b001102862748008813b1384004409984ba001204ac25b0009024612b8004811f094c002408d849e0012045c20500110226100800880db07fc004405f824a001202dc1230009015e090800480ab04740024053813a0012028c0990009013e04a8004808f02440024039811e0012018c08d000900be02d8004805b015c002402780aa0012012c053000900860028021000d007e002801f000d00660028019000d005e00080170005005600080150005004e00080130005003e000800f0005) (q (ReplayFast.packedGroup 6 0x14f477085671d9114f620e85671d99107620e853d0aca3aa220ec41d1d7114f629e828d0abe39f229ec45f0aba399a22fc42b0ab63942215c3f10ab238ea1f8c3f10a96389a1f8c2890a923852144c25b08be380212dc223085637aa111c3f10446096c1448d9e87e30fc46eb42238a6e088c2a38d648a6f14cc2a28d4e8a67104c2a18d3a88270fcc2a08d2487e70fcc29e8d0e87e7099c29b8cfc84cf09642998ce884b309341338cd4849b09641268cc0850b2aec3cf85db0ec5078e0f18284841b078c629820d0826319a12cc1e304b20fcc62a440d866610322bac3330ae916f62b785748b773b6477645b59dae3baa2d9ceaf1d8916c67578ec28b5f39c414845ab9c8e39722cfce451cb9166e7228e5a8b33386c71945979bea382a2cacdf71c15163e6fb8e0c8b170a0c6f042079ab2081a2c3cd5b040d16166988d448b0734bc6a2457f9a62351a054c0a919e915ee0548cf2850b314c12c41e3850a078c6144285984a30fa11dcf410475098679f823a84633cfc7a241ff83fe337210bc1ff19b502a60ff80a919bd080610b8cc283ff15ec118828504c208040ff8c8c8af7085c6634579842e331211dcf4304750b3e79a82ce881b3c9420645759e46103223ccf2108f115ce78f847886673bec199456f9df20cca22bcef708ad15ae77a84568ad33bcc1f345679d6a10762b28ea485233a0c148428f9d020a3a18cce7f06321074746431986323a6a2b2c55f0aca39e420e8e888acb0c6474b455f9cc61576726855b9c6e1566711854b9c2215266fe845f9bce10ae1f88dd28507369414142819b460a0212ecda104b9107e6ce825a87e30a2420f842b1b360fc46d5442b885636e220fc41f1b8d081e6b58206849f35a4127422d9ace08b2227cd6304450a262a38289089e358422f8d70889f113c6bf45479a96151669b85439a421506685853d99f214de672853399a2099e1268cbc84b33194106424d882614cc1338259190a318c1264533995e32c2209cc5107e7309461d41fd977207f2149cbb703f908ee149823b07e63d3a11dc23b1ead0a4e149841307e63d32209c23b1ea90cce1998f0f08263c12199c3331e31115e22b8f0d08263c0a22bc3331e2d0f9e1f38f0b08263c021f3c3331e290a46148841d1d210a4618c8e9e851f0a3c20e8e8e851f0c6474e428d851a1074745428d86323a62141c283051a0fc46d9428d88563702141c41f1b9d0a06140828307e236c2141c42b1b7d0a0620f8dcc84bb097414083f11b5d0a062158dbc84bb107c6e5425b84b609741f88dac84bb10ac6dd425b883e3722103c20704b6117c6bc425b889e361a127c291049e117c6bb424f889e3612116c28f045a117c6ba422d889e360a111c28d0446117c6b94223889e360210bc21705060804644825c842f32bc65a420d841a0a0412d824f190d08366578cb283fb08b41f381fd0446083410b84568a63198455b43e38e7e1d0c3a2874102c20f741f1449f9586133c24f452f86f20d02039c171010a01ca101c17104050aa61548ac28a5b1bcc0cc8c6118be18c4315846301b22ac2295c30116220c0a294c49f1585149e2538ac28a4b1ce455c45238e262ada290c737157114760d787b08a2b06443e0450592f22b020dbc1b70a0903360668ab0868b0d1455f451386862afa288c341157d14363b48aba8a171d9455d450983521722283c1910429140e0c780f285c70b8c55e450185ca2af2174c2e9157913fe1738abc89fb05c403940c7818e2ac2068c0d1156103260648ab089f7032c55840cf819e2ac2019c165006505f60be8ab489f306cc241417982f22ad2033c19300cd13de0c7864e83a7074c55c41d983b22ae2274c97b1581139e4be8ac089c725fc56044e1836e2a7226fca39158513765198ac289af1dac55d44d38e222ada265c9751581130651b8ac2897f28d456144a189422b0a25cc61b156512de0b8857e894b187c55944978c2a2aca245c61d1565122630b8ab2890b1db455d44818c322aca23fc763157511660e0850c84a72b044fc83a306e50806129845918d231ac0e3847f08b231a40e38c5f18c231ac3158c4f18a630f41008c21039e308a23fcab1189a314c61e82011842308c053c0a7157d11ee26c811303b5115e22b8bca881b10347964479881a3caa0fec1fd17ed0f9e1f38c0688e334cc3a38d3488db39244758e4a88c71bec0d08161035a056a22fcd6f040a35b222ecd411a8634cc69a8d27160a347a1d2cdf910f637ea1b6c73315710c2655f833b15da0d1215cc11307f9095e2ac8ab2848f27b41ec4233855a0f8c0b0417f82fe2ad2113cab90b5a0ae2107c46f025e10fa102cabb0f4a2aca0f7c36d156607b62d6861483b711d41d241d782ca14ba0e2c80913d6211208bc9eb13b1030e1868309159902a60ed825703ae045c0ff8c8f03da08cc11381c5018607bc1028c6f18e2083c1238c231842318462f8bf317ea02a42ef8ab0848f2fec60782471846318460285fb1565091e60e8c0b183630c46228c4d18b1089e1138c2b048e071c6204233848e071c1198c4518b607146384257995e32e20edcccb1992095c0ed8cba84af07fc6458261050a08c66578cb683ff095c22e823118b607fc1198c4688bb31b422cc231189a315a118c1ff18863104107820183c6309a0ffc1e3044e30b20f1c23108b2) (ReplayFast.packedGroup 6 0x1d7a2cecabf06ce098c2894227844e2ae22c4c80f0d4d12de44c85e2877f162425b42b989a20ae2135c26b0722184204acedb1dba0efc415408d811a02541fb45818b3a160425b48538f7a1512260ca4b09812146736828e909f196427b478594b2138232fca4b1031073e32f8ac0814f029c0e78ab08eff16bc2d8476d8efe1e1435bc3530d6d0dc67588ac10b963ba42ba82cf0e3e0b742b984571dc63b941b88ec70b890c663b68e690631212e4db8edc9093008400f80d9156218ac55948478f362aca41fc7cd0a2920e66fc8b191bf517062e0828c8ec31d84558465f8cbe27b41b948379572347423888359a4e34f2419c46907f62c4440f43eb87d62ad2418c3f5011e0ff222ecd4308ba3474693482d8722180a415c417159920963b58ebe904711a41fa481f88d20ff240cca7714750b8e55e82e915ce0b8a3aec79b06d907ee3ae81fa819f112c06748158e12064c0ad40cf8086053a01fcab1007e0d74067414593d60512405c53102a5200e3bb877d02a114c62988ac0900329cc1648a3a8fff0e9470147fd908a03b40a18160809f032402784fa8ff7188c1d04611848a18423fcc08504051fde62687748fb72ad4084818502f91f660d581608e932afc1a18b170ea116f656082931daa16ec3a485bc8fa7173c242468d85261a747518e091c32380c34647c78d0e1f066678ab519761ac41008cd719d51efe14985bc8b5f1a742d7428d9d461a7414645cd8526173218cc69d06311ef634385788f771a7c20f47b78d3e09723d8c69f05011ebe34f858a8f5b1a1c10b47a98d0e08023d2c68703fd1e86343869f04b707f412d479d8d0e152e0fe854a8f1f1a1c209c1fd08251e360fe86870d3e0a261448e128f1707f4343824c8a6f1a1c0fe85368f1307f434387878a6635323c2c68704cf07f4133477f8d0e09660fe82588eeb1a1c0e3c1fd038d1036149840c8aeb0a4c2ba44578526115a2d9cea30b6516c675185b0851f1a7414742918d3a39cc148476d9d463aaa3b5cea31d591da6088850283b3044c0ec476788ba1d966838d108ec3033c57080cc8ebf1f9c353431d912a225c0ac4315862a0c74566475d80fa2ada3adc26904de052a3a8cabf069e0d02315cc610c56317a106cabd1c420cc4106474b9572136408981d28e933b9c77483711d8e3b3a39ecedb0e123b7239cc11302fd0d0e55f834f06851cd616785730e670b7438f472d900e202c0ac42a1957e09b4150472793d62782392c777156d15ee34380a98af602a435bc6b1199902a610b80a88d0f3204560853119050a4e78486870db107f60fe86b7156214fc149469d9cee39d434e872392262ac238fcf4704751c7623383f48e1f2af42c8890507751c264df89bd02c11c1e04385ad05fd19063208ac08dff11dc23489e08dfb09241b383048df31a3c55f41459582058431d87d1028a2112332cab90b42199237bcab30c46168425c46f588d210fa36dc36714221a6236cca11156918d655b87410c691b4655b87410cba0f22367ca110aae2192366c62f0c5a2b3a365cabf0d8709cc35dc36706111ae61fa83fd047e017c0ad468d9c2e38bc720868c867f03fc07a8488841b38a471e8e5283c72ae415683db067d071e0f181c704191ade149804503f91ad676d89bf1db91ace066802f01911ac6670818d19c51abe72483211c951ab66848d1086df39241b78e4a8d571484083836c82030cf408083748d532b043ea89eb0cc51a9e3e485148d4b11dc55a46a390d22d7443546a18a9a21a234fcd9705a6366234ece7506c239da34dcd330eaa34d2113ca770b5a089c08385208d1b16ac2f085af1cda16c4147868c8d330de443486958aae2aca06fc7d5038903666308c5f01b2037c0ad4693809a183a072c0e501a61222347c34f05a11a362da8ead0b7a3afc344ced31dcd1a1e78384771e1116f62de856b059e15cc33fc23105ba098233ec74302c119e655f8511162a0b42334c83f16ae2102332c7430a41198e1b9812109c5198609281190a49195e3ea80ed907a03b44224653958227ac325464d957a1f5452d837484a72b043ea865f04a5192e56086250c7518a63148ab88c93028c052814a8c8f028c05285ea8c8b069c0d285e48c87184c0bf46418cba26fc265463f87ea0bf408a8087058918f6558803d01be13ea071c0e301c22b3231dcac109c6139c3e8865d02c104ee273813b06e518d632e85228c671f2c28a46298b421d0c313c2c5169e1482312c9ab135a0582310c38f1582187652484be8c372ad430982ba83f707ec5584359840a14320bdcab506b205ea309c1f703f22b32308c21d0a0d183e01b80a5025a00ca301c2450a0d17de0d381a5029517d6102847e8be306140c482b08bdb07d428645eb87320e5c0a545e9829a2bf40a745e7830a06240ad43a387462b0225bc5d9096d0d861b0890f1579179613b82790295178e3f285148bc3395c72c83311c7a387c71445df957617763bb84d68baf2ac40688ae709f5174e55880d90ba301ec06645cd9dbe15a22e5ceb71da1171675b8eca851b3a9c73d828c8b83393c73245679c4a38fa2b2ce251c71157e6ff8e128abb37546f4444f9baa37ba20fc44f083d156e69c8d4c8ab334e46a9454b87e6348a2a4cd0d1a45151e6868d2884cf099c67d4545997e3362126c24d19a5150e65f8cd28a83))) (q (q (ReplayFast.packedGroup 6 0x296455b4aa38a162d1426b49e59a7a2372143cab914fe279213fc27f050e0b42550c79114611c6e058865d0e352a7e2e78970953b0d241b1891295332b0c53a84de952f2d9c4794a939c0e1662548c3630a212a3e48a8a8d88e22ada545cab70f3a11c448a468d9ba20e946ec8e070b321a32544cde5074a2542543cd11106d2a163bd84d6950716841624979956631344bc4a798cba132a3fec1010ffa0cf24fac9f5134e138a533c82b1be123460f988d094bb2cfc1624a598a8e26e2529c1a705511c6e33e871a926b24d41304a519016134a514c8511451290641b824e947b31843188c5e94732c942504a378ef21f4a51ac7750a8528c66f88a2d9c0e2812515c04306a20322514c3190b79289675885c49447374450fc44f0ffd1bde37b8ab28f63161c3d84a1d91b61ec23d7c5870f5d286e46d87ae926b24fc1184599926a166250cc9351c5d281649a8e2c8f5b1eb449c476b8ed624e246ecd5711b927e66768936936326c455d49dd93ba2afa4b8c9711575178e44785e2915722ac55f49ed937e2aea4f4c64d1579271605383588b1322542c447bb938a1eea4f2c67513a526ae6308c5f135603624eec34f0cf12756423850c93a72ae42d6875c93a306940d3875a939f04b44e6c12b02951e263c487ba9397352412749199a7a24624dcc9b911f9272656089eb0faa0dca344c5b50d11271e1a98546938b341c3c449c182aa2b840a947c78f8e24da43fc87f126d26fe2e7879b12e126e64d78d3c8f1b2ad466786b10f1926de4288319052216f24bcc35312f2338a4b5cc6118be25ac06c49b586c62b324d9c1511016264a4d8c88d0b090efe2d383be935f11c468f4979997625e24d5c1ad0c61265e0ab853106e5265661b8ab119762acc626862b0d3d25760c3895c932707d4269499184960bf24b4ccbb156a333c35889688fff1ffc49d498f9bda25b24c6c8471307029c23f497f8d4a2024393497d818614aa346cde5074a1a324bdc0c3060925e61a9869f0a5b14b46704977957e0d4432382d092eb355446e49739db6232c76e49718ef214324b7cceb126d25b6701893a92d706ac31849698a860d4a35dc6bb157d259e022804310791db6486876c92cb0d4c689496386a615223ecce491c961abc3ec46f78b421bda23cc47912791f6648287d892c31f54471468d9bda1a32127cd51049d14de29b87ba8d131a24343476d855a1db24afcedb125a3b724aec1f102a1256e44681590aa6075a329c65315812566328866b09ed194e52d865292af25442b2495582b216a62d483be92a71f544f58a5b06e525462ae8942929f2b0c52584be929b1f541dd45e38f9a178a3dfc5b5104a1efa4a5c4570e6919362c9864c8a7f14fc48687d510792526492891d05b1251e357815b128b392418d8e4a918727ac40489e28f7f3b4c75d8ee71d9e217439a46f7817202cc3fd84a516661bda3b6c6690a7208ca2b9c573127916f648b88550b7a230a34fccf712121db21b8c91706e1081e7078917040d1a3670789170d191a1e48b87be8ad3383c67b89090f4a0a4c3438ea30d3a1a7c2a0c1fd0a8215a24a1ce0f0abd166670785988647383c191479d921233dc3ce478f921233dc3c7478b92121e2a29bc90919ee14da3c4c90919ee1e223bac9090ee90d4e67b83528af733dc2bd89419a06346a49fc917059d24f648b82dc9277383c70b493999ee340249bccf719fd24d67078e18925f27ac40483128c9b243432647a19586149c58184a08cfb1d0433e478d99ee383c48487a10abe20e43c64735922e15d439a492d919606a4384491f89b222fa48dc65910b124662ac824e8c3b2b0c30e48399072379248bcf2f09b63cc222ecd2d08b91d9e55c8d1f1a561d9a48ac55b0f750c0e1818aeb0609079669981e51a69244e55f8513162e14423fbc7f7121330840538c2291fb344c69388c491ef1e446f848f3957a24342c983ba91df203c408815891db052c473c08505f9238e56089eb09c5238607184808fb30c6c47f87d89107093c3dbcd3d1aa1016e02d815a849f1e943db42078f4a15fc69682071a821ebc6aa8597049e0c8c3c8859b1be21dfc70385b51c32220c3df47bb8f4a1eea46ec7a5049d161e3d2858691b71e9410347a18f4a1e823c6c7a50f191f663ec815a91a712b4258888691a312c40db45d7956200f42eb413b89ce04ec0928160919f395c2f088cd88da38d2356cd4108ba11c435648cb8832106c0ad469b8d362ada462cd3f1a0e1522461ceb11d75205620d84191029230638e846700aa0ffa45fc113104522f63528a090a091e966af81f51ab91dae3b587a5115f22b466b47a58f4a33ba456cce119c6333c5808ccc915713d437c46318c6218dc0b048a99562228e2e78ab2913f2ac40a58649052d141626882b689cf2b042828b5909cd22362ec85db02b1221e0c581871599220e7168ee71c823b4c72b8851104921fe65d885310fb33ac67686b1199a150a430ce531caa11b471a856490bb3b8c22b45858f3611fa2bfc5850afe34cc69a8d2b1a3e2c1468e4859958229241b94291852216ca2d8c2910b611ede11687b68f5b1eb4677476b8f4a33c22d9c76b0b6521563b58ec08f631ec434f82838506378a415c7b11bbd1e463d88ddc8d4b286435241f5956e1e440fa8ab08cbf224432f47d395761e7c3e9475f900e) (ReplayFast.packedGroup 6 0x22342fa8bc1063a059444b839b112a253414289b1156a2ae45e389cd179717dc56e8bc9856e275a4e6c94d1782023e18e8165112a225c4d88285156a2f1c55c839b099e2b545638af713ae1a9415b89cd011d2f1e24e8ad50bd52f160fa8892978709bc5df4bc195821f544f58595156d1e3e55b8b388f131e3c3c44bbf869e09a4547c043113d1e265478788977b2b044f5885897772be43654bb98a6227024a6ca091012278c4f58ac0917b22f436c412594b6253208cc119024a0b125dbcabf176b0d9c3a44bb39c6a08325d8ce21157a159c5b64af19562192457845e38bc604c43af4baf95721e6c314453f938214fc0a94bad958613d42934017802e003c0098ac3072a2e525d4caf9071e12a25d0c277171b179432487f8962b292451c4ac584da13d421f4a9f84961f9c48f49958d4a11a44eb44c1958622442604979962a05da29fc53f15611f4655f83570cf100b6560813b023a1f442714025804a00b40a8491b95860e5c24f459592362b02047cab50572141404780468787163c2ca88391be1048e55b8c4d0eea21fc5d08969024628441e18ac0824731343ba887f174225a465d897915f231343ba887f174225a45598abb0f3e265465d8a9f189a1dd443f8ba1132a25a465d8abb15662ea455f89cb02462acc55d881d8f3e2c8a091cc390d3e318462f863701722afc18483790d7628442ab879f10120afc36d824b10e60ab41ed896b0cda1ba4091881d0bf62dc41628abd123e194a40ec24b0aae1e7c24b85a7171a1f9c4ac8ae5104e20742744a9f95722b1434d81e513561a7c61c8a9e92f333342a1897918722ab45594b8d88d2133c5c683fe97571fdc2a1471b8ef2164c52d871a939709dc13c89ca95ff203457f4ba997521f1c5d08b8497530e3c56089eb101228444f04ac59a3e341c6a48ac4974f2afc2f283089397272c5d2c5f7150d0a8e55f875b05452e8e6a4897489d313a45604ba194b2272a5cfcf1d093a3c6a5cecabd01860b8a048cabd02b60ac411f82e901220d925cdcb190d7205fa5ccc1f101b6175a5cbc88d0bd92e5656184f5053717dc14d4b939a5635025c8cde5171f0e944c74b8d81321c1a523c0830bcd0c1e5608a4712c107661838ac280b70a6c56140479572044c58c81d9158e011c02d4b8b9572044c56383ef09b613725c4c11304ae2e2415d89d68d572ae43cd85ad0d551f463e881609713095c35286dd02ed13a62718b4b09d105160a28ac096132af403d8b0895ab2b5455c4b879a0e151c5c2c7f712d10526432814910d92bde55a811308d22b74041813915ed232e46588e297070de44894b8182b608fc56083ff148e232c4b04b7f877a0cfc1dd41ed956624840f642b794222ad412282b6860f133c1834b7d95762dee5598aa896f316442844b7795761c944494a87956e341c543405b80b604240ad4b7596ea2b0a40cc2c910312dd65248b4896e704541624b71814e2afc168834f11512bd657a85008d4321e43504b6f89ea2c0a594cb29157d1a1e7148e430b561dfc2da8b070d0d2db61988e5296cf204c2f14a39958628e41d54b65822a044c1b643598ef20d625afc5cf153a2ac25aec2570aae1f6a5adc4f316b11ce655a84690e712d661b4845896ab2b0c18e894e947b04bc37a40b9817202cc51e8ab295ff0ab415747ad8f5a33843b587a9024332ec57f8ce281db03b40904ad986a22b62405cac110160dcc5a9ca5b156d16762ce8abe8e37030438d49d5814e27521f6c72507d92b8e1398ae28cc304643304b5195522aea0f6c1ed15652a7654e8abe955b28dc55d426584ca2ab25a7c35f11a128ae5158ab094a7294c56149f593ea2b02542ca8515752d361cc81a50ed12d2656184df16d612fa245c48b15651a4e13a869291272a8c55d45a9912616a259ec3570a5d26d64da897a96732aec59bc77915452cc64f583d8856f1a9450484d9056d1ace0fa87790d652cb650488c296572b04524864a80b705fc58c805a965317944554b2792422aca591ca9f15752c7616984fe963305fc0168176962b2bf40bc4b09861e14021f6c1fb07d92c1e7738ed3104a2144582c3311cad2c0e1d18a490f412c0676388551da6289257cc4f5157d2bde15d817f005a1ae257ac6b305612bc603b876095df2aec3b887930a191d7655c875c95d70144018830095d3014c01c830095cf34443b38d2d0d592b961cd895a92c325845604ae3901a045a56fc895156626c45b48adf020a272256fcac1109e2ada036c2570aae01b235fc53103ea011435f814e87230e4c1c8864895bb09141c8891e95b72ad40bf88310bcd089e55c879b044d265e0c4803d132d2b66487834f0ff904861b984e3024208ca3c4cd1f0f111c8e6e88a8886af0d5c3914ad7871e208a347cabf0c921a3a555caab157d289675e83708aeb23bc41f81588ae73b1c75e8ecf1dd215d449a857308ae2894772406d80da05da2cec3510c92167256ac085158d19860928a5d0cc12aae32482d080db01b40be448b89162d1424444178226207a208c41708222b32260c4c11585255614c8954827304e45554ad38d6225ba568c79309ad212e4258eda95970e7c1514ac981ba019a563cab909a2044c1f741d9957213440ec4ac59a2220d41274aad8896083a0f6c79b03d92aae09b814a854719241514aa98eee2a8a52ccd071a22)) (q (ReplayFast.packedGroup 6 0x46431d448f999e37445458a231c5238f47298319160217042b28d070f190cde05c873c85f3296c1b787d90c6a1b440fd86b285e32afc1cb8399130d09fe234827d871e051a016c02d157d094e4d5853682fb1dc43c9873f0a3901b63cd85ad0a9a2d943328b2b04a500b60368ab9005a05f41c78b3082fb20242688b15022627ac29484b70dfe2acc2a6855304fa19644ec8b2d02fa139a13ec15910020b242c0825387fa093e384863a840f17f4630408b96ce2552036cab1005a01b44f5880903b22762036c65f157a0d3c4c686f90a222cb459884cf05f20bdc1018bf915ad00b62678be91012022c016830717f626241038809022e022c01687d5060e133c5f48bfb131227ac2ca86a9139a202437f838f15661e6c1df85530a9a15d40ac824b0fba2a7c1fa867d00da0582103cab91566045c0bec113101227ac37f8257071e04bc419892f0a9a05ec0c4892c80db0454541402d90122af40368809099e05f44c68abd01162024559879b0aae1534016811682fb2ea408b406d95722acc08b8113101227ac37f84cf04ae2ea4097892f00da12c4256817b02ee062c2f881f90c3626d41b1823f148e0c020a3c12f17e900b6558875106c60da446984b1091e0d3c40489eb0dfe133c5f48257025e05ec19b817d0c96043c594820315e22cb404382f501120b141ff84110e8600b20a2c2790c1d022e2678be9101227ac3de857b1562095c78e849f03b2246c51c83990c8e3bbc4f086a50dba333c66b824f093e07645588647073228e448d8f1d1d62081c04586b113d6127c40481d913c21b747778ab10c8e28e478e84cf17d2272412986d50a62196476381451566010c13f85e903ea0d6a0a2c7bd199e335c4b7885304a632ec5d5896508ba15ec2bf8dd10f5e2acc3cd81450aa6213442d80df11420efc2ba41459c3e2acc6e88961028e27ac3ea866308e23ac42678e351cc205146f283a510be2134506854d0b2e037c1b783231216166c3bf8d07138e27946008e411cae214441286891db61cf44dd8be705e1081e55e8e21069e09f46e887bd13d620244f086dd199e335c358896f1a0e344425884711dde2acc3de857b0dba333c66b86b112de214c558834f066238d473089dd0a2237941b1836914120e942a68ec707c6081a127cab91a3e31345698be510a615fc32b8abd04a61b5465d86b1175630246a4824f0f6220ac3468351130d1a3670f83231d8e2af44b087d50dba333c75888091c6a27ac61c8ab11ba237646028bdd1c8216ac73081450d1a3b6c4c78419083638a406c89b70f761c8a32bc113093e191c51c891b0ff20d3c44189cf03f205ec54888d287c7195c55842f18d9a12e2045c6b108e227ac24f880903b2278436e8ccf1dde2ac432383991472246c78e8eb105e227ac24f880903b227847778a3912363c742678be90daa3b1c1cc8ab10c8e25844e4865907c61a944048ab1069e12c425682df0ec2213442d868f0ea22acc1b18369111a221c31988a101be28ac13f827b0116302c56643e39c3e1ac43de86dd199e335c4b7825319762eac4b2814713d61f54331885308e23ac440484cf1c6a15ec559888d0bb218242fe8e6107c62ac44bb8bec87c737440a28de5074a213442d8a0d0a9a2a5c422836f07c622745bc873d040f352410342f1957a38841a784b11a0e0bc413e8dd085e330e43de857b19ae25bc429857f15ce1ebc68883311c6a2ac45598c4d0bfa39844ee875118c237941b183690f1628241d2854d0b2e271c763832313ca166c600877f1c82395c42888250cae1a2213ec68f0ea20a8c13e807704060bc427f465792be2e6404a41458cc61f4437e86570e1e0512605c41109f1261e5f68aaa8dab076451c8ac107461c9c4c389608c97095c08a86d502f902ce05880b30c95093e68f824e931f2134431898e981325945ed4c01909a218c600498f9bf6263a5edcd1f1a4e300c5ed4c059bb230124aac55312a9093e4b2824e980f1de45598892931f37944c74c0597ba2fca601cd0712c51a1e55e8e210d0d30066fd8de515412ffe56184cf071e149a3c2c77b0f091fde3cf85df19761fda3bacbd30eea2ff666b8cbb199e1e7c2ef4bfb8762273451d424f9a4e093a5c3cd49156a1ac43e38965170e093a5fcc10f0bc92fde5458722962b0e8c58a44b78f9612da5fac44b15892fce5168be317e320e46f64ac989aa0c024dbc5671cb221844db47f78fee25bc4fc88ad175525e62f38ac902b5220e4bc8ab4849f341c55b8883049e2fbe2388d1f12c529464018a5097db09b45f5cac116612fa61d18a4907552f9e2d08ab297cb214c3b34a978e5a18ca4f4cabd0faa296c54b89e897ab15ec429857f17262f525f1ce0914092f867048a1897bf381c50c482b90560f0a5eec82b1be51e463c883c297b734fc46e424f9a7e093a3b5c76b1a29214e3b58d168af71dac2bd469f8d3e15223fbc7f710a51ef63fb87bc8eeb1dd44294b8997122ad25e6c08515ed2bc600a8af0824b049455e4b85814e2d7a330c66115711eb63e38ccf0f5a2e1250ecccf0f5a1f1c5e68d49143a25d45c2cb8517a121fe5be8cbb0f521dac6a487f710fe2f3468b8a1d17b325d45ebcd0715cd2f564ba8a1c97a71dd43de4bd19a2e344c22e4bcf871e28f25c9cab91a3a11c45c94bcd8af62f0668b857e939b2acc44a8abb1782) (ReplayFast.packedGroup 6 0x2af4710820d06620c644df8ebb189a30e40168ed50b7602cc7638b011d9e170477485650e6a1c8c22b89151dc61a7c76d8edd0d6a106c4d540b3975e282405982ad10d608944d1899f07c5190e31a8beb0c771b2c2ba463597d6186e5618af88c03095c2ab82ba8be311245a7408b980e022a0becbaf15722b043ea8a5b13d6194c4b08a0913ea21e435089a9129219a4492821101d205f22dec7f70f8d15d65588ab30f1d125671a84948ae70d9c34988ec8a6f2eac48a8c02892b178420c8e4088ab38d42cf859b1c820cc470f8c0488332f7c5f88be087c7021c3ae4391815a02bc4d843739db63b7442480b910290d666f28a6702310c0e4518358844b0abc4358379132102361a584d902260dcc2f885e7047e08940468303066a0a2a1b9c17f1006271201fcab10086179c0a9817b14a2015c0fd815b004e00fa19bc8870c850be66ed8b8e85e31dc4568427b8f121c8a129c08b048f04bc598408b95622afc04586bb15c5022e5968ec7011600b473087bd04ae2ac455f8ab30aae333c66b8ad310a615346f286b11e362dd471a8253157a38841988247040e11a46e8817b1a922d4450e83a5031232ec2cb895f17560c8c4b2859b08ba25d447b8a2d1c82395c42882910b6a3ac44128ed31dce252c7718ecf1d760c645d9896d1bda2e1c6ec42478f7a095c0458ab30aae333c66b8ad310a61ac4016824719762eac4b2845d1dde094c55e83311c422dd471a8ec71cc215346f28f1b10fe3ac46a4897512fe0e940bd859703120c8c4af859b0efe1a2441288511cae39045168b8714cd094e0168ac304f62acc129427b805a187208cc3a51459022e0458ab10d96215c431872681172cc47308ab30aae333c2a68de5157e2ae43cd802d1586292478d8ab104ae187454c8b7508d21f6c045811904a7154c3ea831d0cb22ef208ccc4d040e37441d289eb16a238d455e83311c421ef42bd8d1d157211c42c18cd715a6214c5c987af0b2e0c8c2cd8ec70d621e6c65d8bab12ca349c4f288f7145a390472b8851052216d455c84711a3a30e45588eb1104a3b4c773894b1dc63b3c75d8319176625b46f68dd9123204643ce4207889609b415083910de9073e5618a7507c9022e13d8ab880db2af444388d30bce01ec1958500805b2cb4559855700da00b40538809166217d40978b88805b022c016806d034a069c5588abd16522cc2036cab9131a022c7108c390f7a15ec3588ab30aae333c66b896f10a615fc1038dd117261ebc0168ba30f220c8c55c879b08e234741d2854d157e2af40e78e611d8e2ac44ee86f91bca23dc5168c4d166204bc23489cb1a0e37646a482531bda258c4b689151c521c8c7218b05176216ac42883190522215476985bb05e211a41c78ab913d6292424a8a7700d90bc678e8eb11d763b3c774873508ae3b8c13dc95f0e7a062432584b0840f2ac40458abd005a0bc43588c390f7a2acc2ab8ccf19ae25bc429808b1a0e2b9c5d18d490aa615340e7825715723474626825312c6263435887bd199e335c4b78abf1a0e34445208ab908e224546ed8e21156221fc41583230f3609fc7778abd040e010c1a78e611d8e277437c85111bca299c13d8ab1149220645e2818f178509ee78e83a504f628b47588b910d0e3b6c76e895f0e7a106c20c8019031212c44bc811507c611cc055817884a728d43c58cbb18c21ddc2fe835a840f11545a7408b94b6073c4f587d51566022c32c8372839f2afc0168ab104ae051455881cf157a31341988e210b020e946e88c390f7a15ec3588ab30aae333c66b896f10a615fc2a68e351cc23b1c0168ab91a3a2e4c2388ba30f5e1e44191859b040e2ac455f81cf157a0d3c4048ab3099e00b424e8a4909222cc45e28995131a04bc37c8b5d0852024457a8189007a07ec1f689b2840f3c74758877f1a0e34441038eef0d96379447b8a2d1c82395c42888251da616ec6a48a411bb237b44b68bb3063215cc75d85c11d9e159477487230e6a245422b89631dc60cdc3c542079c6a2af41988e210f7a15ec3588ccf19ae25bc429857f1ba22e4c3d78ba30f220c8c2cd8e610efe2ae42388d1d15622afc1a78c4d040e1ddc4ea86791bca352429b4207957a0cc47108dd11c6a3b1c61c8ab11976048c6ec8c051c82395c42885bd104a0c643448bb31db63b7435a8a230836094a0e7cabf005a2ac412b81cf028b051459841cf805a2afc55985810c021f5452d83a51ba21ef42bd86b10aae333c66b896f10a615fc2a9854d099e38d47308ec715622ae468e8b930f362e8c3d787910c362cc43658bff1bca23dc5498eb1039e32ec0918dd91bda25b45f08e410b56233c3bf8851104a3b4c2dd863506c2081c70f82d511420efc4e486590aea056412587dd15ae1c1c33e8b72840f31343cd84711cc230e44c682f91a9211fc103848e8c6b037c42688c28c371f544f58553139a0efc461885b0c2315d42ca46018faa296c40489eb099e2ac412b8f1d173e2df45988bc5132a230c097814516ba21344cb8ab91702037c420898d06c201140274581957e09fc59842f1957e0d441784537957a0cc471087bd19ae25bc6888e35148237646028ded1c821ffc72b8bb31451147606c878885e3069c0d289d105e218441514145828a2b742fb44b78bda031a258c7431505024658480908233318405c89ab0c02)))) (q (q (ReplayFast.packedGroup 6 0x25d4234827d1ba223dc5498af9025e2b044f58c4d03f207dc102811309b220c420b8e6114923b1c71a85e7004a2fac045812f129a13642ba805b15662b044f584170faa292446589971789009655e8e2106620894758859b1a0e2e1c720877f1bb2395c5c88851041a209418c8ed31d7616ec7678ee9004a072c0dd8d1f1a6609aa012c02515f22af42f8844312fa0d8c1bd8411095a2e7416988e2804b270401285310f962162012c5e7025e11a44e08bcf00ae19145d08025031e2e5a050c1a914921f544e6864115b20ab4436866906f22e0c0228ae915d6029c25b406d811613644a68beb117e092c0898469082e15d455f83591566016c5608a49025e2c6430083eb179a2e6c0d48809081a2fac097808b022611a458c83eb128e38d450e8575129a2afc1ac8de5074a165c26c8bcd0e722e6c0d4806d014220c40a0841b17d615d455f812f01162acc4a683590c02136445f824b056222842958379057e270c5f58575157e2b043ea812f040e022c26c894d082e016c5248641055a037a20dce1f0646166c1038dd11e3603646678ab31cc21ac465d8ec71a922ce43d68c3912ea2eac1128e411cae21441488d07170e37645c88e291c7a394c18c88551da616ec51285c10aca1c8c6268788881b2af41a782b100f614ac27f837905a60afc43689c30c820ab21d1c37910d9050630e8ac081432fac097808b0e72062c0c3894d022611a426c8b9b179a2afc5ad841700b615d42778315028214ac1b1832f110e02740508b0915be1d2a0a0cbeb025e022c39c846909b225340898b9b15822f340d4861d00db2fac097808b156615d44a68abf06b2180423484d916b622fc12581131062105c02d8ac114922be40368abd139a2fac2ba8abf1582022c02d8a49129a0d6426c8417022611a441888bf04962d6c0978ab30c022be40368abd0faa202413e89eb15ba0e8c0a08641169a0ab43fe8649167a21b21d1cbcf0c8a2e2c1df83910c2101b64048abf13d6062c0c3834f0be225f41bc836310da01b420882ad0faa29e21b9c6bf15c900960ad85e7004a05ea1accadd09b2092423d83930ae5033e4e4850b0a6207d4067408b81162df2112cdd11bca0e9455040958f36173c38d86f70ed9022e04a8beb0aea022c059c12f0165022e5f58575011602541128abd15662ae456089ed1d620cc471a8e211a9211c468e8cbb0f5215ec2c18dd1143616f44298b9312ea1e44191859b18723b1c35886cb1bca0e9449788f71cc2333c516877f189a2eac72089651cae29044288dd9104a2e44769820d0b760c6475d8ecf1dd2341c135cbab074a37946e88963122a1c8c2b285c10b8a3b9422b840d126a11e42e683730ad10896560805b15662ae43cd87d514962fec09dca7114ca0bc44618a85064e27fc1ee81c4812b2afc5f5805b15722acc09785750276112c021895d09e613bc1128abd01162b0457c83e5012a09ac21b84db05b637947588e61066238846a48cbb0f5216f44298b9312ea2f5478d8ec70d6211c468e8e35074a24bc2cb8ccf06462eac2cd89650efe29041ac8e411cae21443df8319041a14dc17c4095909602540d88b8506b62bbc3bd82ca85b7167408781da82772fac2ba8225157a31341988e351a9232ec3d4805b156616f45ea8853172625d46e887911c420c8c2cd8e61157227b461c879b15f23c6c0458ec70d6211a468e843715823ac41f2877f09b60b6c56089eb14922afc55c824906ce230437e8bb70c7e0ac44ea87430e02064c09d42db9bca0e9449788f7199e28b45d58e4112ca395c52088511bb220945c88ed3041a16ec18c8b010f7e170476d8edd0d6a159420d89ab17ed089602d8ab917d62be44a78ade8167081c55f408b80b62ae453a8ac11492137c55c805b15662fac56082250aea1b2c524812f099e022c4f588090165089657c81ce80b7016c0becab316ed016e5618beb00b6048e234827d157d03b64128ec71da616ec7298319144a17041d2895680b72afc5618beb025e18d40768ab3158227ac089838f099e11a42ba801700b62eb45818a530c8a2f3c404844908861b2c5d3837906d20d8c091808b141205f4560808b141225844c582be82fb0afc55e898b0d1e13a4169882c824704bc45f841704960274367833681db18d46e88beb15860e3c2678cbb0f5215ec78e85751a9238d455c8d1d08e2160c50d86431bca0e94404859715823ac44f58ab3157e39845d6849f1a0e0e8c091876b1bb22e4c5c8897511ee2a4c24a84550b622144412822515821f5456184cf17d60e3c55f8bad07462ae4559879b0c6a27ac4048575137e00b416d8ac30c6a2ae43218beb025e202456089eb15662afc267838f175a0e8c626849f024637446a48cbb0f52341c3b58b9312ea0e942bd8d1d08e2160c50d8de50b2e23dc54984551d6237645c884950b6239844288825091e2b043ea8baf02fa242c076448f9d8e3b4c2dd89bf18721f543588f1d0aea38d421483e3091e2afc1a78ac117d604bc0538b8512260da44a988d31771123e70f89530cc614c44e081850312251c4d5892f091d0f8e55c858485b72f3c184844908860de41f18abf06120d8c1b483790f36133c1a784ad05b60b5416f88ab16e22b34416864911c2125c0f8818f018e169c383804512ce092c57288a1107d0f8e2c280a705a20d845bf80ec844b) (q (ReplayFast.packedGroup 6 0x2ad4274c6730dbd139e0c786550c9d13963a682ac89c714ec43c884089970dfc25444c18be62ac215ac8e511d2058203cc0790e21074655c84d5010a074214bcab106ba0a5a159c2b3056a056a25bcaaf0fd9123e557867a80172ad43738b350dc900260058aa7001111f654d800a88f3288400544559262002a224c92b0015001e3fa800688871fcc003441b8fe2001a001c7b9000510463da8002881b1ecc00143a38d22001a1cec68b000d0e4e342800686f71a0c00343778b8e001a1b9c5c3000d0dc62df8006860f16e400343038b6e001a169c57d00050b062bb8002857b15c4003427d8ada001a13dc563000d09ae2b08006800b001c28f800484ab001c28d80048003000c28c800084a7000c28b800084a3000c2878000849f1394004421388fa0022104c377001106ee12a80048283094400241278426000208fc2090011046e093800481e3047c00240eb82360012073c0f10001033e0758000813f039c000409b813e001204bc09b0009024e04b800480e3024c002406f80e20002035c06f000101a6035800080cb01a4000406380ca0012030c06300090176030800480b70174002405980b20012015c02b000100a60148000804700140118006803b001400e80068037001400d8006802300040088002801b00040068002804b2b04012803f956a24ba012cab70aea009455d402d96722ac2012cac116622afc0168025014100b60168b75004900b61c78025005a2eec5ba402d807e2acc01287eb141204940168b74807f00945ba805b157e2dbc559847b025e033c234850504960ae426889eb022600940928921101227fc5068a11112600fc3b8877b10f221d4567824f137606a427184e715b61f2c32c888d0be9049649082be819f301c129405b957e009402d80a189ea2dd202dc025157206ec52d826b157e1f54559879b04e608940a089eb00b616a40508125004a2ae41358ab3157e09cc05089e904a61e6c05380ce824b254c32c812511de00944f4825315662ae43cd85ad14b62afc4a98659019e176c44682990a2a2b643ef82c102c20de40458488824b23a42c887d1024905060a08abe84d7009455c81bb044a2acc135802d01db0a1c076426b804a2ae40dd8225156624843cd85ad14b62afc3ea827f13d6202404a82530912022c0468ab915661e6c01281498cba19844c0408d857a023431684b109b629f4535811515ae092c436814905860f743c24225958629dc26041bb95722af40dd80a1156506ee55e8ab9004a06ec53f81cf005a2c9c55981ed175e1aac0538aff115506ee0128b75157211c468e8c4d17a615ec2c18025156624843cd85ad1d8e379455f8abd069e3884358827f1ba220241d281bb014e173c73082531a921dd42448a1b12de165c4298323172625d4112826503ea1ddc31e85d3197625cc135806d95662ae453b822700d909ae78e8d071a2229046ec8b911c52390c2d58b0510a20a444978ccf1756258c48a872317620c643df8eb084cb2acc55c879b09ad06ee0128ab3157207b44f68252828309cc132839d159503b655981ed0bc62232067cab903de0c22050cabf069e1e6c13980250df20d1405389bf04a607ba045c0ef0115023655c8ab30b5a248433281e3057a022e072866880db2acc55c81ed0bb2029c49085ad09161e6c33281e3057a21b407286370fca256c3b0818f00ee2ca202dc65d0cc2132a016cc07005900fe351886d049622f2012cb7d004a24bc560402597d615d4045894d15ba00941c9806d00b62fac01286210aea2acc560812f0faa225c44a803e80db2af421b84390d1d00fe4f5842512a616541b98892804b28745f585750116253455f83591bca0e942cb8ccf19761ea455985bd10a63984560812f0d623b1c08984d908d2352471a8417106201b41818c39189a2eac4b2845d12ea009478d80cf011601b40fc81f7129a2fac26c84170aea2afc56084ef13d6028455e834f007e0c3c03d8b1d011900fe0508abd066238d450e8beb0aea022c4a68abf06b237941d285971c420c8c2cd8ccf1976016c036830318722eac5c38d071582292475880251e3635243d48ab30b7a214c358896508ba25d4626811308d2136441884171cc204bc2f380ed007e3742076cabd066238d47108de514ce04647208e5710a21dfc65d8dd91722109c71489c11c7a015c28e80ec819f081c6e888f71526033c02d8ab301162fac4a684d9117e092c56087d513d616242fa888d0b29033e55e8e2106620894758859b1a0e2e1c720877f1bb2395c5c88851041a209418c8ed31d761efc2dd83711dba17044de856512d609ea050cac117d604bc4f5857500b6022c4a68a49004a2acc03681f903ee136420b87d50282028406785950bb62d52050c05b17d6022c55f8083158213bc09780a103160c54295830706c610420a0cbeb0aea2b043ea812f08d227ac045894d0226136441885e70142112c021880a811b020c187852b06c61044274403f8896010c046803e8143202421389530a6214fa012c08b00b601b4181820509b225345f588bf0496105c2ba8abf06b22b04524846915f227ac13e8809005a00940508abd069e0c3c03d8b1d010606a4187864115920ab41d1402597d615d4045894d157e0d641d28a1d1bca165c6a48cbb0f52016c55985bd10a61ac4667806d060630e45d5896508ba) (ReplayFast.packedGroup 6 0x234e1218506807700ec01948cb8606147203ac08100e9230626288b9895612a245bcab914ea1ed245ac46b10d122ce26884a880ff01fc03a4307860e0dcc24448b194961c52375c6eb02c10bbe17782ed06c9228e2418ee68f8b1f1428a489d9d9e3b8a444c10908121472442cab70e86164443f44bb897606da43fcab70a462d1c38a47199bb237b2017c0cd01921c64017815a90bf2af403d830f05c921660ad85e710af00f40ab426187f22c3c1fe423184620982429cce10df6338a425c30307fd1c1e3838ab8899304544d1824b099120fe40d8374907b283438443a3956a2ae433682c507461aa241dc24507e91c1e33687068993132420283f8905b09d4138814a905733843798ce2902f3b1c24185b51da63b9c33f48159b2e08bc6cc480b9b2e1f5c6cc47ef880a1fba402c379055e15345594801810e0bf23a2c73f0e8916de47f85b68f6b2ae43a087b48fff01f42c980c88ffb13dc0ac44f9848a0d920cac19509f11d163a28ace8fef390472b407580ea13f2109c21315991fd615681610fc221ba3f9c7eb0fe3282443745778aee056a33fc56f0ad60b3c247867e8fdf100c56647ed822a0fd23efcd111a4d1f2e29d89f10cd11186201846107f916963a185a50a411f1e5598921156616b42ab84968c472ae433687410a49168e55986230b4612e23dfc447041d12f652f84bd15790dc6269837107911ef64448885159d1e2615787888d7f2af452d86be8f771ddc24247b995721494290866d0b420ab23dac66f0a491ece12588df05f91ec64ff87af93ce27823b6c4b30ed9055e0a88af302ad1eb655e822906160ba23d4c46b08ce21923cecab5142a19ca3c9c53503ad1e46099814a8887219443484430c8d1e361c1838102951e2e50889d68f13044c26c847b10da21a4125847707e9075608a867503a915f655c866f0af91e160b082ad0fc621ba3bac7770edd1db625e84be83070e1c0c145958b2a2b0a3b5c0fb02a90a6e561829a8ec7088428347578f2e1dc4286410d821a140a3a9c4b309511d3e020818902a51b2636484d68e9b101426483fe896b0fc471f4223844637a2231c6f30332118a199c3330969193e199864e8adf15bc327474b9dae3bb239eced91dd51cee7238e5a8da3340c68c46919e823d1225acf250969193e79184b4896f3c84368448f9e3e1b421f3cef107cd04de08a89a30496123c32784b681e7063c09b810d01e518867248e4b0c421a42343ca49149e292c34383d48d13133c34445f3831e0e0c07b80f28947128c561421f881217ca10ac191043e0e0410a4737836223e4499457b924e14da2b1c563156507060e0857a8e6b014401882fe8e3300e402982fe8e2f2adc38c8b3b0e2d04a60d584090212061407d81288b9316440d4875712021722371c6e315691b9e3738ab48e2b1c5455b42e185c22af20dac1b515291c6e0d688048bdf17bc558471391662af2388c8b515791a5e0d5869684bf06b412f470f835604a20eac1d51571082e0d7820a8e1307045524707957215f22e1ce490b86392a377cac314ea0ec2260cab10ef2164c26046e599c21bbc67141838712052a031c06300b2060a370c8f912022b3a36fca0b0dab277c5b189d6896b12d479646d1896a3caa35fcabd0faa243c45846b5956e164435146a98dc22ad2351cab70e861c5223cc9ff13c211e4435469f8352164448285c88d2323ec567468d810e02141b6468b8f3e1d8a344c24907fd1a1e1158abc8d0b04440878ab90f322ad21a0ca45147e2b3a19dc34116260cea341ca110d030e6c4eb42a7854e2b0a33dc22b09660f3233cc4d907dd19ce55a86770be1198e55a8a0b09fd15de19488eb1579049e55b871916961c52073c0e7024e052a25ac5771e5212d479345778aee2b0a330cdf31c0e38245f846578352056a253c4b5144e129a329c19104d2087c10a464f8d0224a43f7461795722acc2d0861706e61cda325cab5142213fc32787e70c95193e1cd88648c9713fc0ac437b956e292c3894107956e041c1bd8712857b2adc15e8161073a0e8c3894647956a1b8c1c982bd02c1190e55e83bb16d222da320c6370e9e0b0a1c9cab50be20e4c37146378ea61d5c1564635956a1e9c33885f08c433924725833112062af230ac79f0c29050617e81410601186655a837b073a1b821d0cab30c32046c1d040cb8ef21df4558804301950c0e203840902b5046e559861906061852075c0eb02360fea30fc4b30c230e1425445f381f6147a2f8c6df1569178e20480fb07a5171e11f840706c907ae69981eb1a6915de7938f290aee293455e45c391ea23c40b045bf859228ca2decb330c3d16e655b8593157916561bf85948b6f1f3c45c42e585ca2af22ceca6d14c22b3a2cac4b3094d15f63a0873a8af729b43d18aa48ac7249c2ab8562894712cc25142e783662b32172c2e516160b9a220ca1113b506ce0d9844089073b6c2058edc88831104201845b090515de79384bd1e5115c64378b3510d915b641e8b611075158e2b18ab28ad3205c41088688ac718545a086168ac32acc3cf85cf0c2914de19d8abe8a63298c5378ace8a3f0f4458583d283c334cc0f08d348307044c23481828a3b0fec58883fc8a3720244ed44eb836a13aa28cc4a31585145e1e683d500ae101c0ad450f88d211ac36f407980ee01e45258abc89ff))) (q (q (ReplayFast.packedGroup 6 0x1b464848cf70f0d099e4848cf704cd09664848258838f24240e343f399ee24241f9464199ee1b42054ccf70152250225ace0f19ee24243d284b48bf31f8c3c28b3310d516f6559879b0ff612e62de84b88b4724842a988648abf2b0c25584c50a4d140e1ea83df0a4d139632084e505850f462e787fb0bf10e8607b85028513248436742139566173c49085a3074102761e88213079a02741e8425b99ee383c484825b0abe20e41444915922e193c48a41af835e2b3254bc5570236110a54acab50aae284437145598ab208b2548c043152127664f989d8952303dc545c453029d23ce07b814e8eeb1e6c3ba41e98e8e07a455c410d81ee04323e7cabd0f9e23ca250cac309661282541cac309aa0eae56183ab0a51017602e815a95031e7c26b4791958613542514135826a1e422adc55b083d29f611584b307a929e63f1886a94df0c245584a6b83d2341c69a8d1110692446488890890e3155c490887094cf27a46f843ab96420eaa4c3c5eb0492261a4cbc0450086210a28bc15b0452145a12fc9970562097c0ad4a6395761de4285425f8606097a52fce070cc237e46fd888b1bb222040cf87b7845a1eda528c3191d75293e181895c8d4703f40a743cb81f610241e545b38d4616ca526c0f707990146170805105d1291e55e85931481044608885f2845b1e94116441f8f4a107a12dc7a504b5088e3d2822285131e941444a45849215c2520cabd14960dd251fc4d901060bfa51ac79f0dc522d623388b4846f08dc283430186020bfc1bc824b10dd199e33384f7073a1ba202ac2490d1201541fa4a3382261002467c30500e20bf23b7c4cf09b6137a38fc5cf0ef21dba16ecab513990b3e7148e430b561dfc2da856f059e1c7c16e848f0ad63b9c769882510a2233a29dc2ad046614ec3344393956a155c3cf8392911737e44458dfa8f8f1f1c3d38ab29453119c200405780ae0f523cac7710f2a135a500c9e71402278a512cebb1139288633a84f6943b04543388675156a11d41fa48af88ea1412141c4bd0966137a0ffc283115e07fc67747938baa1e4a243c4bd090e137a11cc2390a0d286e55a812f02ed283e0ed847504922c7c1fb4027804e01740bc487d9976151443e49a193423b1a2d9c11d02c116be55a8557156a1e9c339425d8b5e16ca116c22d04b9085e10b8cee850707fc67842818502202c14149f58502377a4f4c2811bb90a3e737828e91a709c446949db921a276a0f5ca0f03d51df63bc877c931712f44c5469986ce1a62402c36710091ece26d87b28f771eec55d47578eae2aea3b1c381048a1d8a498c9311579194e1c082450ca515162bc85448ba3174455849db8b26276a4f0c53910850e561ca850693b71f5452d88ba939b155c2f8444d889a100c1ea49cb956a1e6422149c991222b0a35bc25904ce1ada376ce5306311bae37686ea938b1e6c3b749bd957626ee3cc84d6936f155c43447ab957611fc5a184d6897b12f455b47558812042c13040d78fde035c06e830283d71eac38441e183d60784566421d843a0a2a0cfcd330eaa34d20cdc19b033e2b324c5ca4b131526d672b8ee71cda3b4c147882493671dec4fb84e093472af411482e2933f0c0458682fe932f08a40ad498b957a08ac55e835d05d117be3bc85930bdd26265258a3a930f043c1fa497d9496134a3f4c7e90a2925e64f889e292e725cc55d497786b62ae24b9c7990bbd1df6558877d007a13ea0a9c0fd02a5259e07d840907ad137653a84dc92c33384671819912bf06840ad40f1829e03c40a8495d822a19dc1fc49578aae12024aac09902b51cce76385b50ade0b3c7698ee70ad61cca488cc4d038d1f0640a87c0902f0a4c40b467f852619fa29ec69d1d4607f440588150a790f9e14983e6883b2054751869d03fa202c20e8ed08af320542bc441f9016107a12ec80b04b914ce40a81fd0a66354a140c80b0501162e405858a842f205410b4201902a08020ffc81503fd0fc60fe880b102a0fc471c425b902a202c12d422383fa205440582228a9720542a54413902a104a215c1fd10162054215428983fa20544058288849b07f440a824c8f0f07f440a878684cf20541334259902a09620e3c815038d0fce40a81fd07e634a2368c0a90da112d640a880b03fa12d22b7c2930add0cce14983328c9f0a4c327456b852615aa3ebc91109c108be3eb822f1579254e0a5824505f9253655d82850f3e05642ec847e80b7053c02d815492971a2c55d4949957a056418e87c906e91d563ac875502c124ce21e8eee92631c4c5ab8710837706ec0ad492d957a0ac4172492b8aae28544324929958629dc26e4927957229d433b852492372af41a782e486770cec55f46e7956a1e7c373491985263b5445185bb0c9e15ac48ac2cf0e67123c3994903957e0de4297834501461792054c0a9102b320407e8c829017202c40a8abc92031b9465d471d84921c7247bcac3099e165223bc47708d2276a3b5c1850ed51eb642f87ad02b523d6435839305590b0653a8a3a818b0b04062815891e319d427345a58b4a2ae2475ca771502149a13dc27b04fa1222472ca7709b60c121d0cab302c215341d04035956a28442ab8442806700d4024803291c70d9c1bc82ad100a1e1241eca71107923863678ab5022621b4437825708ee05da469c22111a50476269811d0e29) (ReplayFast.packedGroup 6 0x119c55f846b0a2224f448781fb00e617941c9850f11ea063c19e813696cf21a41568ab307252d6e1848809156a2acc3cf855716830de4221497b83f60dea1a9c46302a10c36319824b11da2d0216acb5b15722c3c5908ab714b62aec2198b62832f0d3c46884cf05fa0c14467897b06a6021c18682d506160b5c0f884a501c612a4063809f007a05540cb815a8a5f296c2c886bf12622acc07c81030aae129424480a70a5d2d8e2358467169e2ad43cc830906f22acc2ab89cb077a046c05386f890df164443743bd877a0cfc4984b4f956a1e64406830906f22acc2ab8b4f0b4e176424b4b4f956a155c5a74b61814e1f1a5adcb0f16af02dc558419b8636066a5a7c72d0c691e1615687850a9a0aba5a6c9f51be12d2e2a7886a966b2ae43368741166915562aa8ab48ce72ad43cc85510ce51a8e35184f6968f19f438b4b438b261de426945558aaa05625a0c1a5167f1da407b448583ea121259dc1a5055115562aa87990ce5121655d8799090920e626a88e684272acc1c98212835b06b441c426b84d6058259ac2c5167e188a599c83712312cae07e84f68a6b2ac448685350bdd2a862c883070a4524ee0e385428c632acc318867d0a9a1222445cc6101c6317a2aec96d1276222c2ae819f0ab50c5e55b8d0708e22a820cdc321062e066a590c42f161d2a9e75e8ecf1dd215ac199821704762a944c3c3e71dc6120a4a1c55d0632250c20f48c59c86395a429c24b06c906b668f8ab910a606b4462493f954e338249cc8551da6120c77385bb1201236e55f83670a6d161e009800f130d0a062c382809163236c140458b8b0e162a348c8db0b15085e49f86908407085c49c41ff83fe24e203ecab709fa080c03e88b1157913a650484e895ff2bfc55f463790fe18da180c99f06012c0e5818aba96032c0455e4a3594122172469ca35156920fe1be812f088e1bd2086c38d021906de27681b68e670e04469441f8e66083213ac83f083d039e55f86bb04ea039a35fc34f0d7d141e55a8ab31242155c438839302360ab2073c27101cd08d611a8506963b07d428546d18da2107a58dcd49123124de3cc847e8a6734f42ac422d8a6608b22f7c5ef1561168e3f585a291df23bc20d8158907f341c36844b7904a3aec7698ecf1dce3b8c2b584b690172ae453f85ad0f4e19dc1b641af901606bc3104821904220fa1d6c3ad076a27023e0c7c1126d2c56022866890fb21f449b4b118dc2142249dce0512752c3e352880913ad2c36122814a96170a7c35d4b098196135a581c5cf129519363f7864c95e70dfc4a74ac186a20a2a12dcab5199e1ac412d4a6b957e0d2c28949db8b8e216201dc75b00751c862cd8e411581158e390837a86a70d4c182856305fd24f635f85108ce32ad43d386708c9b1adc1e743538c9a2c6c4ed41ad86a606b453589608a5b0d4c2968ce2896f0ccc1f3893f096e1a4449e823a932705440a98992879f0f5457983ce8337066c0ad4b018b2224144984aff905a1aea0dbc451095e0d540f981b695df01ec0ad4aeb8c521ed40b04ae394962b0a296ccbb0a5918ae61b8ab119762acc626862b05190436095810c81cf2b0c541829b034e039a429cd1f1a7a2314429819e819301a40644adf90a2209433f4ad990aa3b4a3d2cdf91bf6222c3d2492b8fce24aa429c85306a52b5e55a8ccf0d62104a338c67105b92b4618b831f15992a2e0218a8a9597036c06b452d86a60a342964ac19cae1dfc42888250d390f7e1f083df081224222b1c0870ac52abe267895293bf27cc4ef4aa788c6338a108c2110c4926b67248e4b128e0c7c18b819a91d3202447446978cde26b432e87410d2d27363cf89cc954b12dc49e44e9956a0e6c2744aa18a92156a54dce3d12f3380c49d8e289293167451d46f399c2338c4b081a90de525063cc87aa924738f437649199aa208b248bc3531a26349a484c305119e2552480c56b12290906120850691d3282439347339c5638f443087331ca518de38a852303ea1fea086c1a50219139631b84e48583292c16048b9911a046a3f4ca731311106e3e487e8867b001c20d833c90df23a449845a38736168a0f4cd3303d234d23decdf90f7a37ea42ec80912f11f4e33884f6849b33341268ab4816f02dc55d47cd8ce2213a05bc0b7156e1de43e98ab2816f02dc55a424d849a2172211c5b5104a1f3205bc423085a10cc21a842f0de902d605b80b490bb0d4c480828c8e13248c38440b5816a053a3e6ced31d763b9c767885d12291bee3e687e70a291bce37986fb02c1084e559879f042520e66998d3c84d709ac13e86e2902f292c55b4815921a25222fcc5f902c1131e26388b88447088c4a1480b9c920c5c72547fb81fa05522bec5a70af91f8e4358b3310dd1e96440816089872b0c25584c30a4d1e1e2e081fd0e670cc470f42318c9e3b8c49f84570462123e247893c8d6f12ac2578acc859f245c167445f922e215440b428d99ee242435b41fd9c1e242467b87a5051a202c0fe881508be399234ec9170e6519fe48b89188a83245c33f453d99ee242470787a50a790a4e7078cf712121e9414988151d461a744058540883b383c67b89090f4a1072299c90919ee14ca1f8ce0f121233dc3d283f08447242467b82228a97242467b854a8827242467b84128857383c67b89090f4a10aa126c9090499)) (q (ReplayFast.packedGroup 6 0xc961a683470fdd0bce2238abd069e01ec1728325110e07cc179484784420142392c229079d18567778ab5025e044c55e846902fe081430a85f515662aa43d580a7156228c44e08803007a0a0c55f80fb157a2ac4318c34f0f59185610284d68aef392c357857686d72afc279836b0689154608a8b2a87132acc2a885db0c290e1e777843707120e1c555452d95760ee6053858485c72af4172807b02b6268c14140d7877203ec1da82e300a2255206ac7410c6102ae06b8acb01aa0c0a044c0ab0112035a25dc5d70ba20c0a0ddc8d7157606ec55887ab108d06ee4f0889911222dac55d81bb15462aca179c4ef097506ee0fa8abd157e2aec4c681bb14623bbc1a78913156a0bcc03b807b0e4a2adc55989b1031e179437c88ab086e137c1f284bd0bc614b428b42f385e60b920ddceef087624cc37c4053957a0d3c03b82390ec2140402981ba94633bbc21484270df127864f08abf15762504558898d1dde224455e8bb493c32acc404828884732af41a7807705c1086610c823893972cbc420479390221e4a2d1ca090b45077604d807103b9219e12583f6872b091410a4143872a052a003c0070286219a4dccab90e8a152a4dace430adf16ac3bf85b50ade085c247856b160d26be76388551da61b4a11ec23d02b526b671a85e110a23b1c75988251da616ec24184b69353234448c49a793e20c4a4c3caa50b96261a18fc777063d19360ad83030c9925f672a8318863f25f455b419b863e066a49ec12f127923be0c281890bce08fc4774805956a04bc23788048ed31da4561435f86be11424b8c579156a333c4adccd715a5250e0538536927b111c3b548bb8b26243445d42eb84560baa49cc3670492233a487c9090edd23be484836491a324442bc8cd712de344c1f9889d93722ada42bc1151302102c28e483789ea0ec241ac1fb00ee24c229cc0750bcd03ce13b864501e62e3207ac0f501f224c20d7c1af1c910f4643c89e0800b001429c83d0845b104c11648179a3e1b42319c2290bcd13763f3863281e31374561405d82ae03c402e48058312012c0bd47cf8fd6248443247c78f1a0d92228c451097506d61a081b48da73b1c75e8ecf1dd21b4a3c3cec712711e0608a824b07e91da62688518847b0c0c11e83fe8cf32ae4089867885330a64477405780ae0f32341c2050d0505b63c0816c8e87196c5a3416d921605b2395c6490a2505b652184e082d32ae40d3816902da0742369c91508ae1afe7638483113906d60da8ace8d070454369817680ab133c02a464d8212207a266c4cd159908464d389a90421191e68888351231161e26785868c6f04242048260896f38d420f85e106320a3c25b462790f220122eacb43156d16be4f48a308a6b2ac42ea85348ab3010c1a884fa8a97189c55c411f961e11a408f452f803614b600c801d10b1143e2e48ace8a07156c54643f187e21e1a22fcac306fe133c28c429f956e152c238855a848309c4120411f9572047c352850f053e2afc27a8abb156a1e6423f82d315662ad43388682853f2ad414f86a50daa02dc5588809157e10cc29782df10f61a6214fcab51576117c14f8ab715721e6458588db1562029c4b8445f874a37946e88d49197608040ff80a9199a335c62681c70a8627e468b857f0d22165c55c8d1d1a561ab44ba89e91be2381c2cc811f0d4a2aec2968e351566140c78e8ab5156e341c6888837123237646f6896d143239042d585e108be2ae408f86a515762adc55a8ab30aae1e641c985f10c6a2afc51b8ab1169e14bc1bc8699057e078c001888d0ab1117e77785af146e398461c885104760a4422f83171285156639584968a5f02dc2198a6e8a5b223c0ce41af9c960c7c0d7450f9586140e08f889515721a9455984ad956a155c31a89b088d7107c528446791fe1f3a18bcd1d062e2ae208fcb0f023e2b0c40b84be88cb2434523423b956631342964217842e08ea21ac469023d10c62da8e290a82390c4da442d855a2d2a088c1a502210d4e25e8a4b0f41067655a8ab30aae1f1c31a888c823f2d5c590811f070a111c55b8abf06a6119422d8ab508d606dc219843510120c2434c837906c621cc3268ab30aae2aec5598ab5156e1e7c4698647033a164418386368843251c4d6885686a712f45258502823f2c3c234811e866b17943248072823f2c3c216811e861b169c24b42df8896065a116c559135e08b216ac77b0585065e0218ac0826f0ab42fc411f961e2d5c55b8b21161e0b5455f8abb16a62ad409b85910d7e2acc2ab879f0a5e065c5598591157e2aec232845b0862108413b864511a222cc16f84ad061a0de419a836302360c1c56685cf0c6e047c3b0430d957e1d243248b3e832f0c241688379014e046a09bc13716422c3c16a8ab7157e2aec55a879908ce2d4c2358b630862108413b82790c8a0a6c0cb85910e8614bc1bd80fd0ed22e320cbcabf04ee09e455a869515762d3c4e58b4f09aa2acc1bc8ab50f3224841df830d0c6a1b8c47a888d12b6092c2428045119e0d4a09bcb21161e0b5455d846708d62d6c55a8695101a2aec233846b16ce2afc13b84210862203455d846708ca116c55a846b06f204dc3a48ab3014e19243cf8921032e092c47a413786f22acc4908abf0c8a09dc13c8431101a2aec26a8b53061a04dc55a879f130504de55a879f101a) (ReplayFast.packedGroup 6 0xdf45ca8649031e084c234888901b211ec6f2891f049604e46a48cbb10fa1ac4088844701ee2b9c68889c1016a25d40c485e718720a044a3828d14b2151c48c89f51be2163c25a80a715222c7225acdd11bb2297c2cc84b51a3e263225ac1e91a92313414685490ab63c6c6f28ab315da120c7638dd1074a2a2450f8e2b1432390c39d8e5710be39842c48a4b10a225341488ccf0b6a12d47298319135e0fc471a8891097d161e23a85868423284416e4009801218b410847d790121e1230ac0fd0bd115362a68614884b10944ec47af8d4a275a116cd0704591c2653d87a3140e1c223d3c39b09fd121e26d84868f2b07944d547939416275a3c3c1590fce145440d87e28f0712cc265476b897a12cc5a44603896613542544221844209021d9c603076613e211bc21b046d1d56428831905221e1a135c39304d5118e6718ce11a6634d40f4875908c5120655e84b30f5905de43682af10a503be08d848101de058209ec179027a05da3a2c19f0ab513866f6896d09c237ea392cd070a8e1c564888968833f07a40cf462989b2254a2ebc45b0806053a00ccab10032007401e805d0bad0bce27782f28bbb056c2e344cb899e132a0cfc471033e2ae40c981e502b5170e31487b503c617e20e9cabb0f36177204bcac309e2149a01cc039012e074a239cab30aae24843d385ad0911009e55a84730226009a164c5c303260b22386cab71496164c38a46a7847e0c2c17f4683957a0d3c496466f956e049c2728a5713ee1f5a2d2c5a50fe9198e01e889e8c5f09e413b862f0bc911be10f846e8cab27fc50687448c5f043c0c14625938619a230ac879055d16fe48e89b887432afc13988da8307052c0c183a08b471fe40a5457789ee139c3fd4561849629122aec37d1195156656184b306fe1da22a0c4d106fe1d5228bc72d0d4d141e7148e430b561dfc2da8b070a8113fe50489d689c325b42ae88811bf1133615686250cde2692262c31916d9129e1bf846f82b60c0c3924465921a29544fb878309c1116655a8557142a13fa0e0ca13038110b6223821e838324940e0441b939621121ffc4c50999061607d8185138103e608180f909150fbe27e8073157219d43cd868c85570de415582be84072be430f4121840633840ff8201024108b61168ab684cf099c46843d584ce26a2002c0b100090f3e058842c879b2d1c55b425184a2168a1c4c55915610b7e13682de870f2cec561436b90de2af21afc46515790d3649b8aba868f250455d432b8896277a192c88f08350c7e44887e885e707cc1af42e595722974292416d93f605b2171c8950ebd0b262bb8e48857702bc0008ac314e616fa00fc023003e258213dc8291ba108d602185e8845308143cd83ee843327f43d7421389b2171a0f5c655063d06ee1a0894882bf1e5455d415589b6129a07fca811575014e508885c806300c45598557124203fc02988d50ac22aea029c0ff156600c44048a1100a621c44398213157503fe559803116d624840f5855702aa2024508805303762ae455f8891157a3bbc558834f15761e7c1c988d31402260c33185f112262adc082837d02be2acc49088d50fc2122413d816106e603fc316862f0682148a0afc2bf10e21ea413989dd054a0dac156814f09de135c0d4830301561df20aac80900622844029889911360564559892115761e7c446838911aa141a0a7c3ff15f60fea029cabb00a600c43d5809b8f3e2aca029cab311222af40188eef157e2ac45b58abb069e04bc3cf898314620a14164818f01362ac43cf89831dde04bc55e880d0872179449789a709ae087c0fa82830a5e014a04dc8ab05a2135c26f84f309de10dc0fa84bd01362adc3bb814f1562088409f83d4829f14bc49e8155029e145a0aac4bd03ea2ac44c18abd069e052c44f803d156e014c3bb876a829f00dc027413f815612ea04dca49156d00c65598eef006206ec55c8805156a04bc55d846f157e09cc4488abd16d62ddc55b809b009a057c164818f046a111c141821909be0aec279843715462ce40fa870d1562053c49e84f7069e04540aa8abd069e3bbc223813f079a08a40ad82e306560bca0aac15502fe035c10283cf13060884029814a85772adc7778ab500622afc1398891157a1efc0168abf069e0e1a11acabf1dde09cc55a8a4909be086657c81d7870a1efa0afc04d04ae3bbc0978abf04e620442ed879303ae2ac40228b1d029e292426f8af90d75053e55e8abf15620d3c777844705060e1c0a780d701ee0f3c110889e81372aec55b8eef006206ec55c8805156a04bc44c846f11222dac0bd81850f1e2a8c0af888d0bea3bbc55a846f0135057e0c78abf1dde09cc558860f157a0d3c097846f05060e1c3df84f509be1c3427b86831306014c0a58221046a01440ad409b956a3bbc0898a1a80632aec5b581bb1122226455b8ab9156a044c55f8eef0c2a00c455e820502be17d43d58ab3014e22340c78283157a2afc558834f030a062477780530bca183c168814b086e08642f38846806300c455e8282806300c452484df15f20e3c049c8b300e3191441f403195723bbc55a812f0576095c4048abf006228243f58b2710c900c655e8ab503123bbc223818506fa145c55c818709b20df42348abd07fa01c401882e5064a13cc41f832d08b100c6049803103a501c604d807103a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed40f18aeb045e0c441ff418b8ff2062a05fc0a71566173c5588abf15f20a8444682e3157a1d4455b85d90e5a189c1bc87e701e607045a2821916520db40d28a850b861ed40f18aeb140626144e182af0f861c6c4228609089226e203ccab115f2063c33a8ab9071e133c0828115157e2acc03c8ab1031e19d455c845b157a133c3358105157e2acc05f8abf1562063c22d8af91566069c32282d110120dda05fc0bf101a17941f7808512f607543ac8a0911c502fe55f818f1572116c57c82d106aa0da41bc8abd14960e3c57c8a09101228d43eb837706e223041f7812f03ea221c273407992260c245d383550c8a0fbc0e88085095201e405f81f903aa111c1278887025e200a273c0bf02ad0dde1ab8379157a292c0c781c114121e142c883d10a4621a43f1837704ae092c3078643045e050a22dcabf115619145d043ff930a1c6a1b6cab7157a1cb410184d5031728242e140f39566173c55880a715f22afc2ec8b450432062c55985cf1562029c55f81c1168a08640c784f7141203cc2fe86090c1a0db426a83ff101a1794322868d156e1fe43288abd0f0a142444985c908b62a143b8870105861a7c18043ff95662d1405385cf141203cc304860d0bfa13dc5588af903821be455e8ab70ca2224c54288090ee21c2c38087d7049a2c420c5c88d0e5a0b8c55e875111560de455b818b05c62af457c84d50c8a187a0c5c7b506da078c30482ae81e72acc27b80fd0b9e2ac40538af9097e2afc5a28219070a03cc31980a704322acc5a285cf156212fc57c818f09ee03f41c28abf16be20342f287cf0d1a2adc273812f088e06dc4498185138207d43808187031614941ff864500fe230442c888706d20502319c2d10af60d5c55b8abd156613dc5a28651149620243eb89e310d218ae40d8b7e81e72afc3a888ab06f2203407986a10b862ada274c0fd025e063435e8447138112fe55985d90b9e2ac45a280a7156a12fc2ab862b0c662ad427487928c672be440382e312562af4316c3790ea118ae5a2888d08b112fe55f84bf0d762be436f461181ee04ac5268633138117ee38085248b973acc75d88a30ad60ccc4c382168a7b2af418589a2883b107429e8ee48b1f13dc38084d68aab159c4304547956a28542aa450995f212f43084183826a060a10cc8a904322aca16cc88701fa27020f5c1eb156d086650486d505b2223410c8b4508b2282455f8a6d14c220244f189f313e2279c4f7812f030a224c55b81f512b21dc4297859d058624743f188690f0a26742fe860909ee1c04385850911f2151c55e423583ea03f436082348a8f0d3c24042d9843228242ec85db145e0004409878713c5086655f8a751572029c1b3854705b2086457c8a7515722afc1b382d90dbe1b5455a8999021a16242c78abc8a8f22340c7854715f2266c36a458f957e0d9c1a187f91059151e55f836714ea2ae410c81a715fd08665a28a73145e289c53684db014e1d4429b8abd101a163c1d084bf04322ad4086882d010a01cc4cf8ab7106a23ec2a384d68b1f029c5398537101a1d4455e8a2f144e136c171888d031e13fc5d388e700e6092c0fd8a0913c620843f14547950a1dc40dd42d9945e126c3a8875f1579002600482d88a87333c09080a90f82345c2bf891112d2344c22e89750502165c2cc8e071be227d452c891889a707ec03b8a41156d129e2ad86d10d361e521e8cab70a46134c3bd84e48487090c45743af921a0f421cec357121a240c558434d901a09cc15682af069a216c3c28ab2869b203413982ad0fe109c6053894a849b27f44f389e284832ad466686e50a8d08ee57389748463273455a421b9d66120c45185cb0461079612685488333045434285f082d7255c55940bd95f21f3205dcab7189a071c43e81990c5625a45598cbb017a31340e3887d03322aec4b480bb15661a2a05ecab90c5a1a6c0f28aad1356129a05dc34d189a071c65d887d033225a41bf8abb0c561fa461c823b0a8633341468c5f014e2afc349858f043602ec05e816b0481086e55f827106ce144a0b5c849043603642f380fb02ae17a40b583af1a921c3c3738918869b31340e38cbb10fa06644b4837f157618ac3f48c390476150c666828d15660d344048a110aae318405c879f0bb217ec2ed85ff057e26dc43982ad07b625ac33686e9058a0e743fe87e704251fa6559881c8f9b0de45d346e783722a1a371c9110a851a0613b82790b1d191e40487f48baf175c55b462d9a3e341c6a48646835b06b448c45d793da2ae22c7cb1b1749151e66b896e861b2acc446830d02b1129e61c828c8333296458d40238042008c00e84b3094d05362f4814d03322a52264cabb069a1f3450885d90d0112de71a8e211c52390c58285b1041a0a3c412873d096d12fe13986de88b729cc4488a3a85bb1a9423486e2829f105c0a783f9022a12fa0d9c557124a285c15f41a3816a13641be854712262acc1b487ef0346105c1398ab30aae0de4406837d15761e7c508886509920b720d1c3690fde155c1bc880d09b20df456685d708b615841fe887b022a044c0d981a30dce2aea2a3c0b505a1030e06182b11731017627d804f00b912fe35282dc816b02d405384b59566044655a894a816b2aec0538ab7016a1ddc28540b5989a071c2bc81ff0152028c0528add1a0e34542bf8abb156e) (q (ReplayFast.packedGroup 6 0x3361278a3c805b00a401a818f1576133c55f802d147a17941f1864502260214114847e805b20244488a2f157601e404e8035031e0f6436a878b07c61a9440484cf157e044c2fa82b705722d642028ab7019a192401640cd8a220d5c07e81b7069211fc443817f02f204b43cd80cc81fb2ac42f784c10e3e209c30386050f1103360b4814a805300d40c78abb112201e4267849b15f211fc4a582050f362ad455c8ac7010600a401a894b156a2aec23f879b1572126c1028ac715f2011e17a88bd0da900a647786d5156a2ae40898ad5099e1a9415b883102f2011c014814a806b00d457c81d1157600d457c83d913e62afc551847d1a9213b4278848d0932126c2e78ab1178a05f465d820103fe02a461c891110fa345c2bf8b45014e063c4488079099e28bc35885c7019a0cbc1ab880906a20d3c4eb878b1ba2387c3528969074a045c34888891a26036422e897513d20f0c19180fd01560504507883b1bca03fc6f880d11c0e2adc52c81fb1232376462681d481fb14742a883d2819b224403c84cf006a12642e38abb15f20f644f98abf09da13c4246849b0b9e2ac45e280a7031e05f407e8ab1081202ac06684fb007a00dc0ad8075161a1cd207ec4f901fe17a407e84f7022a147458741d1956a06be50886d482830fa44008b6481ff27cc01e803713d6052c2f1807502b500d64488e3502fa2aec03c85cf156230e45b48035156a333c48889690d6228bc07f83d91012275c3528a0d13fe06bc2678abf06fe06dc04e81410b9e2ac45a280a7157e374413d8b1306760de41b48ab7161202ac28e81d102ed0506626811702fa32ec10081ff1576173c61c891110fa345c4488b6900f200d44b48d1308ba02a42bf84cf156a0dfc2e38ab1101238d45178ccf01fe275c352888901b21ac41f9889d11ba0a040a089f5078602741ec8a0d13fe06bc6ec86610b322aec1ec89ef074a3acc4488079099e0dfc2e38ab1111203642418eef0d62063c7638e61157e38d46f28ded12da286472085ab0bc21dfc42885b5104a3b4c773856b0666085c55283e70d7e3aec18c81e90c42224c10cc771156d07a67298e3d1c52387c6a4889303d207d45e141e99142229c61c807903aa2ada0e8c60916c9027604e8ab6835f3bbc65d820103fe244443e8d171a26117440480a90afe029c2678ec71cc22afc35d894316e20b446f283691c3e31341a883551ba20e9408b89ef0b163acc2cb848306fe171c444832301b20fcc44e88dd13d237c47038a051c8216ac3bf85b5028237646f6896d1c52178471e8851104a3b4c773856b0666085c55283e70d7e3aec18c8e531c920bbc20181ae828332ec11640ff8d62173c55880a71cc22afc1d082a1025e352444983a503ea20fc234818f0bca03fc3ea89eb071e2adc427865910ad03fe6f28cbb040207fc61c891110fa345c689845d015215fc6e8858b0b2e25d44f48df11c0e1664234838f1562133c7638eb30906171c444852f01b221644a38ab71a0e296403a81e90b3624640d3877f1bb2347418b85b5143e1c8c50c841f1c820c6472b8ebb10a21afc4128ed31dce115c1998217154a17342e28c4d07e100d640485cf15622d14053818f099e2afc2ab8a110f160c4c333838f074203fc05383a11422155c4048b45157e10cc2348035128503fe0a0843d0bca07442e3888901fe07d442c81a901020ab436d899110d507460c785e5087a0e3c50884cf152a0844338811515721474418824f0c8a10241d6807512bd050605383a11422155c4048b45157e250c41f803596e215ec36d80350ad218aa04ec18f099e2afc1b3824905fa021c59c8ab115fe02141bf8ab9143a1d7203ccabb02fa224444b889500f20c7455b87a715ca26c455c809d0f4e0e6c57c80bf1412278c4f985530a6a209c58e80450fc60abc1258379107208644798ba6813b2eec0164079956e00b411b8a2f157602fc209817d11222da403c80bf163a203404e880d017e2c7426a818f157e13fc57c8a9d071e1794322843d085210cc2638085036e05041b484490bea221c4a5845902fd027604e84ff089224f204ec80d017e2c740c78abf09fe1794322843d00ea2164224407983a202fc58e841312b2063c55f8a091012070427f8b2d0892278c1268af9153a0e3c22d812f13e627bc29b82d1036e2ce43ab843f06d2238c1ab85910dc20eec03c822f09ee15dc07e81870139116608a857688932ad43cf845888272ae43cd89c50cea17ec5104237957625640c780bf02fa2afc4c6802d0c922c74051894b156a08dc55f818f0c922ae424c8af907ff0adc36a4237957e202450484ff071e2e9c13b812f0a5e24f411b865711c507566838eef02fa32ec73088911c6a37941d288091bda1e2c1ff896d199e2b5c7598a1903aa390439185ab0efe26b21ffcb690cb21c9c06f8523141a13921f7c10f0be50dde20981d486e31c8c4d6436d98c218e462f402781562ad455c81f90226009c01c8302849f19144594135888e04d421f42398b82172a10cc133174d07562818816817f2acc2e78ab1017e07465dd818a817f02fc0c5ca090da903ce305860910c902fe55985cf014e2d7c25f821901e602fc03c8ab6817f03cc55985cf1562029c57c8abf168a176410c888d0e5a1f9c1718abd0ea2189c55b80bf03162af403b834f0922069c11c85010b86) (ReplayFast.packedGroup 6 0x9c44a5857b16e21ea42218569157a000c2068591148103360378009142221741c78af9107e046c55b812f071e11a444484cf0b8e03340978af9107e0e3c26785c703221244000821104a22ac43248abb00ea1e6432685e709ae00f418b40cd957625043cc8ab1131a135c0fa8859019a2be426581e900d601a411940cd819a2af208dcab9153e093c2c484b3157903361a7885e80df002426780b7100e0e3c57c8191156a171c03784bd092212cc0008abd15621f242c4824b0fba2a7c41183651572043c32480cd107e04bc12885390759033655b89f1110a138c0b0867d0cb61c5c3bb8aba80df002455a80b715f2132c066813903d201ac034806f04662ada066c009019a2af457c84cb071e133c55a85c7069e217c0be8447107e04bc2f3811b1382246c04f81b4819b2ac455a8af9071e111c0668ab7157209964f68ab284670e3c2678ab100522be42c4898904961ecc1b2883f036e0cb41b480ab0ec107a61c784cf15f216241258823021e179441f41398f92133c403838f15f206442238139075e2434014806b034e2aec55b8ab90ef2292c1af859311761ad4386811d062208cc1ed82b513860c0209cc1390dea16242f2824b021e208a0dac0690bc904c63ee816082372af41878af9071e11a444484cf0b8e216422380cd157607d413240af90be2f1442c4001815e094c00084bd096616e41e740b7816e2be455d813104da2be408d413195622634150411b957620fc4a08ab481a7029c16840b7957211141c78191016e2b140978133156a2acc58184c7156102de0048af9016e2ac405a82a0801305f455f82e3157a2acc00484fb0322046c098844705c62af425983850322034c576864910be1842069c2e315f220fc55e8abb1562029c259838501a60d6c1278ab8826304c41718abd069e2aec05f8447025e061455e84b3070a14f442f88590c2207d422d897682632ac409885f70bad04c657c878282372be413c883e81a71de455b40099576002455c8abf102602fc2738abd15f22adc26a861f034a034c5588a6281a70644324845a80131f9c08d84110262112c50489eb001221e40694009823604c43f38a0914ea2acc26687e310ee21d455985a114ea2aec05f81c10f360d6c0f48ab70ee21dec0818373001206d2069c0d310d5133626687e281a7034c420444b957e13ec136812f15f2112c1c786f489f72acc55a8abb017e252a263cabf04da0d4426344e780521bea26ec55517610fee1fb8b2507f5131e55f84f5155513061468963109224fa0b5c4691465011e5598557008e05aa25fca9317e20dc2246c48d061110fe21f8abe8973113c50f8be31c5212da120cccd048112de76389b504dd1266146855a88fb14cc38c426795662aec26c808f156a0df438e81150f3e03f20e6c26712de27e445686e28197203413682690c9211f455d806509e213b40e68ab3156e0d441bf89d70d4a0ae405580cb15450c5e0fa815684df387c55e8ec7059d0736136880d039908166838ab70f6e0c5c5f7408983f601ca032c4d113a20eac5598ab7157609a4324875b13a22f1404482050f3e1e6c55a8ac716720194515408984da20340e68ab715762f14137871f177e2af452580290eb609a43248a2b00ca07ec021835109f611f44e8826d101a224c28889d707b228ec35289f3046a148c3948ac706fe06dc04482b8839b2ad43c541cb83ea18520c0c1cb039a060223ec26d031511662ad896112c510fe1b3841384c629aa1a0c3410b3a137a1f9c6b112c50fc63958abe87df0bbc3b343e98dc6258a1f1ca7d00ae25521e9cd2713c90f3e40a8abc819301bc06443c3838e25bc4fc88ad1275090604e8cd713f2090465d893a81ff190407f414185560bbc2bf814082230aac177857f172604421ddc2ab05de15fc3b38110874312dc55e40c381862ac21b8ce090b310d564fa83c2865f27d46f9432593d20f0a18bcd3f123104860908d1485eb048468b40a9824202a20ffc1ff1a290bbe0ff8d16855707fc054428d851a1522135c28d1a25099e488854484ab24442bc41c7838e1512127cb17049d08b6133822c84a304bc317423b8002145a0ccc10f033108de52b89b2845309541e7421182560fba0f4c4b9156507564078324815b02b412841d18d4a0aaa08dc80709b9011e08d826a806b352466781211572347401a8911116225c402341798f82333c090817880f3333c09087c100f23524458897502f31c545e8416996fa32ec10081ff1a92244443e80791a2e050207fc57f01fd05064588bd8822325d445840ff847622c2023c04712e903f61088ab4813b071c2bc408f8226283a03cc0a91781011e68b8d2b0d5900d668e8ab90152160c2bf84711a123452016c7330c9100a65598895157600a444685f500520c740b288970736225403c828513622ad455c8bc7179601e4047802986fe00a44f983d9088d00a601a8111006a2aec1f183a5101205f465d820103fe02a44488abf005a31340e3887d1a2e15fc3588a2f157601e4014809d1bca00d40c78e611c6a17d423f879b0f3e1e5c3d18d1f0ece333c4b488fd11ba35244498919008e12443c781a7156230e455b8d070ef6152425380cd050227d46ed8b911dde1ec436a81170b2e198450c8621056e3acc2cc8e410b360a8c07e404780f2133c56a8ac715ee011a07ec77f06e1))) (q (q (ReplayFast.packedGroup 6 0xd7655883510086114c548864900b90ade1c082b681af2af4558852f030a0ac4021835d1516262c02e87ad01ae1dbc11f83a706c90e2e0fa823506a2010c27b87ff0ac50dce3a7830286c306144f9842508ee22221afc18511121a94080433f86fe015424042e199763bbc55c8d1d08e2071c12d89ac848f2afc3a880a3174d05160a2824684af17f4302847e828b2cb40a2811304ae2ac455f8ab30aae0b8455e834f06be11a40bd8189067d0d7e1708abd15622afc1a7814509b2044c12b8ab30aae25fc5ae817b0312217c3d683a90d710cfe42f855c85c30084561814502260cfc559855314920c7432c8b310faa27ac1be82e113010cfe010861c828b2cc45598557157e2ae40108ac314922ac412b861d15320f9426d84690fb60cfc2a98a490faa0c7432c884f022a27ac461898106fa051219fcabd069e2d445588bc5065b0df442f89da8637075c6ed43179ba2288c2278be0828b102c0a2402180422cb2188c2ef17ae2e8a0a3c55b12d60a320a2c6a50a39024619182210e761dfc2184021957e051c5588257028a008455e84cf157216545588abf00422af41a788091566133c0a3849d149212445988bc5132a263409786f916ba10a40488af5031200f40fd83ed1325008655f81471562095c0a28147156616045588ab900422cc40978aa902b900863ea880913d6133c558849d16fa2cc45e28995131a230c0978b5d109a14bc2ee80df108200841b08045088e0172174c6ab0b49057655f8bff08d20e3c26781b7107e111c26183b7078e09dc40f89c1021e05743248b59153a221a173c58715fd0b862058832858330e4558893b04b2333c59a89aa857b01fc2f3401f803e26aa15acc390dc62ac44b184a6856719242d142518bea0a2c4eb4199957e0e5c1cc8270828f2afc4f58ab110120dfc26583b70dfe0ad426783ab13d61bfc3c18abd03320f641bf84cb076e133c27c83fd021e19240338783157a0f1c1e0883f025e051c1288b7d00ea0aca15acab905722cb2159c5e70a7d0a6613a87228517095c35286dd110509c60328aaa840b271c1024253957229fc3da40cf9a3e033a0ebcc030ab5047613984f503ad015e19784b880832af4259845304560d2c08e805104c6015c15983e300820a2a0f3c1e709d5083e139820e83371de4272819b0792163432e82ac847725b45f04131909a218c0984051845612cc0284233957a0d7403b811a844337640a740cf92ca033a0f4c5a90531023e26c808e839725640b041c783321bba0dac38b0441068e09784fe83371de4337419980520b020c8c4cf06fe149a0a7c32f17e504e64b1847c826b2af47108506826337ec6f285ae824f0e34526411d957a08ac25982e882372af411584b305c1042e78e80bf1e35041e204837f021613441fc4103956e296c093887f0396148a080c9f30a3503d63cf85df01d332ec0e640e5813a071c5fe40e1876200a451d40cf9a4e081205bcec717be09bc720856e81133acc26e85670632396475d8ade80e7352455a86b10f822594392820480df111c0c2406786fe171a025c1890096019a009cb931a122b9a004c159144100060378ab30aae02dc06784b3157a1f24014800115622adc25784ab092212f40668009099e201c1c78af901ea004c051807515761e7c54e810101d201cc1ab891306d2022404384fd03f620d446480e104961f7417f80e5063606ac08e815b03361df403080db05cd03864368873055a0af4083800a811302dc0678001156203d42598abd15662be42488abb001201bc55b80290f921e7c25e855700260404074807306ae12bc403848b0a2a028c54e879f156e01d42ab84cf100e0e3c57c824b0fba039438380890346053c08e80e10efa0c0a072c2ad02c222d40c9884a80e7028c40384d300e613f40438707055a210c2b880e5026103a657c80b7019e12f42598abd00521f240378ab30aae03d40098001156212440518abb0f3e040403a80cd156e133c403838f073a134c03984fd1572021c38382ad10862844435824b0fba05840c980e882032af41de839d020103d60378ab30aae033c2598abd0f9200a455b84bd15f22aec3cf811b077a03d42c881010e262cf408180a70949046e0678ab3092200045588191157601bc3cf8557100e2844066811b04f217940c18198823712345a040e981d20c0c4ae86a8819f046c55c806f099e0e3c55d8799156e201c559855703d22be400484cb026a2adc09c8abd149600a40378ab30aae046c55c84cf071e2aec3cc80cd100e094c53b823b04961f7450881b506f21ecc182808700d62c041d185e502c2033c0c983f507be0fe20dacab7157a292c55985570f320ef44db86a1036a0ab430c83cc83d3199431182ad03d208cc49083791572092c3ee82fd119e05840438193149e1d72119ca11136d07a6508886a82732acc08d8ab900de2adc066880703d22adc5598af91422155c55c8abb0f320d3c119887310f20f6c3dc8a270272029c5c181b50b660f2419f8619055904e655d850b0eae04e2119c69904e21d420f4c9ed156100be2b0802e836b1dec3b8832682731dec1934135956e2acc037827100de2acc08d8af9019a201c2bd8ab30aae2ae455d8799142226dc221815f150a0c9c30b411b95f2132c066806f100e0e3c0c8824f034e2adc55d8a1113c604d455985570f3e) (ReplayFast.packedGroup 6 0x21b458f88668263059409680370d460c7203ecabd02f211c44f28a4b01c229c43cd8e1f1c6a26c41788a85026201cc32c862104a101263cd8abf1496015406a8af301c2253c398804906f20da41b1849709160ffc11a812d139e0214053810d0e522ac42fb814b00fa03c43b8877b08aa0f644f382ca809301544a7810d15e6084c0de8083037e179c094815b101202143c58bc90296273c0248180837b015426c811315e611841098ab1157e292c06a80e1129e1ecc29581dd1562043426c82fd048a19240db852b03ee07e40e181bd062a2b44094815b01e2273c132c52f17890776404878b08f2099409687af15b6220c0ee802b09360c22132cab1021a136417e82450c9214ac3948a4b0bee18a403e80f10ee21dec47d82ca846b2afc55881b71012136408984610f161ebc15c8405066d04265e2835c81e32ac441a84fc80ab2df455c826500aa062a06bc37f0d11015655c80d701e22afc55981090772015478d8e21066232ec10081cd05de2e4c6a4897502221ac471a81af199e10fc3718dd112ca0c9459983230b36035c71083311a921ac455c84711a3a38d421f8dd1044237647208e570516083451181d680ab1ccc558869306ce092423a858706fe06dc26780550d1200b40a586fd05fa100c03580c309e21e0a084cab301e22ac455f834f01ae0d9c1248ab9149603843b788e5141e24e418582d70212043c0ad802d039f1acc44940f181ae092455c8abd14962afc1b380f115661e6c3b7894f141e0bf444a8115010e0b1444989b10e0213da078c0d7157a2afc1b38a4b049211d455c802906fe133c02a86890dfa0bf448481db010e064c08a880915661e6c3ae863f14ca29c439f867d0f620f742db40d79572035c0788235156503c61c58d490d6232ec55c80d7038e3bbc78d81cf01e23acc730836d05a60e846678799124e19dc3c9858f07350db655c836c874308040e682ef172625d40888abd066238846f28ab908e2347471a86e312ca2ccc1aa8b4d02320c8c720859b1cae1dfc42888250cfe3aec18c820d15661e6c5d788b70f4a25b418d8dec87172ae406b80bf06db2acc2c2425189063acc6f28eef04a1035e55c80d706072acc4df425186aa2d3408c83230e41035e5598b5104aa32ec0e682ef172635244ba86b104a22af41988e211d8e379455c84711a3a3bbc71a848301ae37441d281af14ce150c6678a2d0b361b8c72089651cae2ccc6ec8ded12da083414782910b6a341c73089630632156c181428b9dde39843aa40d784a22acc55f8bc51562010c3298453157a17a407b8649052e035a128cab304a22d4200fcd2704d6007c4b24257912e0efa128cc3904aa32ec0e682ef17261ac45598a4b1bca347455c8eef1c6a35244ba88930ee21dec73080e114ca29c43de8b311d6620243d881af05961884667854306da166c371877f12ca2ccc5a68c4d053e376c5c88ded17c239044d68d071976379455c84711a3a333c111c3a50445035606a8c06846b1dd447885d90f4d03560c58ab316a20352098c72f09ee26c206ac2551976073417786b1157e2ac45598e3501aa2af4710833104ae023c6f28557199e1b8c4b2845d178a08d4096812b1a9225d418b8dd110120e942a1859b022e3acc5588bc502260d3c2418eef0daa0944352828b0262029c0fc8e411cc2395c428877f104a1a7478d81b706fe0cfe09f82b8862f2ac41a78653151d0c0e39188550aca3b4c2e08aa684af2ac455f80d5157a0d3c1988e21090630e412a8cbb039a0bbc3588ec715663bbc71a8ab91a3a2e4c5e2898d060604b409582571a92318408889751cc231341358b3306aa0c8c2cd82971ba2202408b86d51bb2088475986a50dba0cbc667829f144612e41d08f1b0e4606d4331833e86072ac45e28234852f2ac43298043052e273a11acabd069e217c297830307b227cc0c288590f5a1a0c11f848700ee1f1c1b28037074e17a206ac4830d6232ec55f8c3915622acc7778e351496398406a8113011e37942ab8553199e05e411a8029063a3c6c07083d913e6224c12b8d4918c225d44048117074a1b541288eb30a86029c62683d5169a02dc4c78dd91bb6374413a838b1a3d08d661c8cbb156603540478557199e1b8c0bc8de509b22ac45e28e61039a1ac455f8eef1c6a2bcc12b8d4900f231844ba831711261dec3b88af302262ac44a78989036e202436a87b10d4a0a2c16582b903ee07e411a43179a3e033c1aa8b4d062e029c626894f04ea06dc6ed8b91097e37b45f08e410b3e178442882911012045c36a89ad0d4a1c8c15c802707110c5e08985f505161b52170c23f080e0fda11ac1b10fdd03567308a4b090630e412a8cbb039a0bbc3588abf15622acc7778e35157234745c9898d01aa00a444a8f1b1126095c6a489b118c204444ba8c4d01c20f6413589f316660e2c1aa8dd11012045c36a8dd91d661b7419784bf199e0a7c51183a5016d035655f8ab9131a2acc3cd8c3904aa32ec0e682ef172634745e28e610d6238d41df889304ae16146a48a850ee23184304860d0bb604444ba8c4d13120f641358a7116660d5406a8dd11012045c36a89e71bb23acc36e8621065e12fc667859b053e1dfc51183171c82341c17040d593e6292c558835100860e241c582350ffe05641cd852313ae035442d87c487331414587438d8ca6)) (q (ReplayFast.packedGroup 6 0x120c26a8067157a24343588f1d1dde313449d8e6112c601cc6ec84e11c5209bc2f08e3d1d661d543ea81c510c221cc061c7450e4502960dc8128812f062c01b8ac300c22afc5588ab31c6a387c6f28033074a35246e88cbb04020aac61c81cd05de15fc348859706462f5c4ba8a67145a39042cf8d0709aa0dfc089846100ce2af43588f1d1dde39840528e61006e2b0c0308abf156613541bf811308c2019c01986b1189a38d470f8de5074a35246e88cbb04020aac61c81cd05de15fc348859706462b0c5eb897514ce28b4720859f1a0e0dfc2418ab1157a3c74777804f1bb237b44b68e290bc209bc71e87551d66394c43084c91c92392c3918ccf012d029668f8c4d009e37646f6896d1c52178471e87551ca621847248e4b0e4623fc4b5819f0931025e47f896b06ed013e65d8c39039a34445618ab1036e135410280bb04b22a0c28c8c6118be13c425580e28067062c5598b37157e194c01b8ac300c213541bf811308c2019c229810d15620d440db80cb0c92013c259822b0946025c4b381a70bee030c4e7803315de0baa027c037158601840868abf0ca62ac406581b706a232ec1008c4d07860bbc6a48d0701fe34445eb8975156613541bf811308c2120c7638de51e3a3bbc71a8abd1c3e398413883f109e20d8c0f080a5157e00dc5618061021a2ac4065865306a20fc41b1827109e219240218ab309aa0dfc089846100ce114c3cd8bc516120e342f4804f025a03ec0ad85f701b603c2052cd1f1a4e1edc1aa807d064639042cf80a510a20a442da89011dce3b4c4128eb3018e2f12078c6b70ed103761568a7902c1035629786af128a251c3ec85e7030a21e40ab89f316290186404806109fd03067248e4b11fe06140a98803128e064c1e640b18eee02c4060874280c32ae403081d3156501860308ab90605029661c8ab11c6a395c2f08e491c96251447f814705f1018665d8201039a0bbc5c98d1d157211c41558583006e2b0c2678de51e3a3bbc71a80611ba20e942c5859716623acc1bf848301aa128c05d8311169a37645498ded12da029206acde51a3a2ae42388cbb04020aac2c181cd05de2e4c0308dd10b160e942cb8e1f06462cc42418eb3006e3c747778d4912ea299c5168e6104de25b46f680d19bb20326599876480c32afc55c8ab1131a00dc56184cf06a2010c03384530ca62acc3cd8bc51612013c1c685e9139e03ec064815b0756117c06e806101b613c41da83c50d6e065408f8232818f2ac402183511586133c03384530ca60e342f489cf078e032422f40839bca088a03ecde5169a046202ac693036a04342fb82b2806f062c01b8055011d00ee0538342806f202427f8ab316a22acc59b8cbb04020aac358803b10120e946e88ab3006e0cc402a8de51dde38d45588c39039a0bbc2bf8abf069e045c759807d1092020c1878a3f10be14ac1258165189a0de43678d1f0ece39841358259199e08b42c58bdb06aa2d346ec8a931bda166c4b6877f17c239046a48299135901f6587803b10122ac408b8ab3178a015403e807b1a9204ac09684831d6600dc55f834f19760e946e88de51dde38d436a878b199e05e42a186e312ea299c15b89cf113e01cc01e8dd902b619243fc8ded111225b45cf80a59cc202da03ec4d90226035203dc36110b100ee5598b51156600dc02a84d902262afc01d8b3900f500ee02a8b39007501ee1a58ab100862f1403d804f018e029c4c685f5007100ee5588bc500fa2bf43298a910c9200ea03ecab1178a010c089807d014e260c05285f50f3e0344095831680fb01f41ec403b8bce2bf426c811300760b82068c15102fe1a94195407d9562010c4f98151052d01263cd830c807713642f3816304261a9c1c1808500761e3201bcb7d15662cdc55e8ab3157e387c02a8ab1189a012403e8085010600dc0148e611e362f1455884d902260f644f980d10702273c0c2885901ab0b8458740d181aa0ffc4e7407d95662af403e80291e36398465d8201039a0bbc02487671c3e38d41ec88930ee21dec6a483bb12ea20243d881af13d6034436a403780aa2bcc10985e715e601544a7810d07fe052c4e7803702ae2f12068cccf141a1b8c31080d081ab0f641098cbb040230e40e682ef0ece0aac2bf8ab10d6238d41af852f071a03644a38dd104b206bc4f5858b1812333c116825081a301cc128407d80922acc02a84d902262af4579846104262ac455f80d5129e06dc03e836906c6034409680370732092c176813102ae07c40e887ef0571034655f8ab107fe06dc08985f70cf207dc11a87ef02de147203ecabd157e253c02a810d149613640898af308c2084c55882fd0a560914324807d025a00dc5e2835f01e221640fd8ae901a104c62f38187110e1fbc35b81e681e3055c2f38321126101f6558810d09b20bf412286490a5606dc55e8a4b155e17dc33c81f703f22b44078404995622acc55e8a4b00aa01245e2816500fa02140e4821101c20f6439789f30262060203ec05509b20bf4125880915662af4024889500523c6c73084711976080415581cd05de15fc358805501aa1e2c23c8ccf02f21b8c4b28d07138e2794140807c83031e341ff814a82cb012444a805501aa0de43cd883d1496136408980e107b22994398872f092e122c44684f70ca220243d886d513de1a9436682ad0f12) (ReplayFast.packedGroup 6 0x4bc03780611496095c3b785c701b227b4730883f04f209dc2418eb31012038461c83910f363b1c71a80cd0a5a05641788bc5150a063c193852f01aa01ec2f2859b1a0e020403a877f017616d46ec8b91092a21444128ed31dce02641a782b1113e0c0402286248133387c7148e3d1ca60c6475d86bf08ae0ccc49a8aa50b9a17142e085650e46156c626828c80bb3c6c4a7852d05e22f14542832701aa01742cd8e1f0efe28b47208e5710a2108c18c8e531c7a38a45c880d080d72afc0028009156615d4035809900c20d4404b409980122acc55c8a4b00d6001413689ed00c204bc21b876f072a171c084406b800a2afc2ba806b157a0d3c0048ab300c2025e097806f10be2f1442c832d090e14f2035c00915662ae45258005157e13bc2798e611a9232ec100804b02220bbc5c989751ba20c944f6879b15f23c6c0308ec7025e15d471a8427086e20dc4a7876f14ca29c42e3852d090601bc1788bc5150a108442c89391bca0e94404832714ce2a4c2cd805d1c3e28b47208e5710a21d941488b331bb22e447148e3d1ca60c642118eb301be230c4ff83dc80bb0d3c45288a1132e0172030c061157a002455c8a75000a04bc2ba806f05062acc5e28abf0a5e18c2030c009038e2ae2004c17d1586001409180610012001441f8abf15861914541400995860014097806100d6202455c838f099e11a42ba88f7088e20fc55e8ab3137e2afc5ff800902ba00841e383b7175e28244e0818d0d2e0ab41a680df10d60e7412580ce801337445618061000a04bc03581d90176376465d8201157211c40e68311065e2e4424a8d49055634742c186911bca0e942cb88f71c3e0c8c0638abd1cc221441488e351c5238f41c784cf088e120c4048f1d0aea3acc412873d018237445618061000a04bc0358ab303b202ec6ec8cbb04022ae423889bf18720734188832f172212546a482ab1a3a160c3488de5074a165c47b8e1f0646031c55e8e6110a20a442418eb3104a1cf471a8e291c7a341c3cd857500de20243588f1d1412313404b8ccf0aae19dc37484e914122ae43cd83911296224c2ec877b001209343f3892b036603cc2df40979d660e946f28dd11c6a24ec04b89630632156c75d87231daa086c2b281fd01321702060cec70b8e3b4c773891508ae1afc75d83191ca61abc06a85e715c20302067c10f080102664a280d880d70184002863a80c3001430d404d8f3617b2025c0f50f8100de43987dd10d500160be80371586012c26a800515662afc1b3818b08f6161c23a824902261bf449c8397107215cc47683fb139e2ac402680990bce2c0c0bd404b806e2b0c0c584cf000a092423a8ab915661e6c1bf80d7141e18dc3a68115157e0d9c37e806105fa242404382c50e8e01ac0c4840309e226fc55880ab007a012c1048acd03e214bc0b3820a80d7127c03589bf05ce2ac2063ce350b3e166c72083311c3e088205bc25907e5025e72988611c92392c4a2895111fe25ac14f4061958613b42578190800b00140be40338d6232ec06786e2800b031c04b833100660e946e88cbb040235246f28e3500c22acc4df8b030f8201e417787670b2e25d45338a930b3637446f28cbb04021f04177876712ea299c6678d1f11d23acc19886b1006e3c747778e351a0e313449d80cf12c637642708ded17c2390472b85b1000a0834071400591d23acc5048779101200dc78e8eef1c6a164c4868e61000a214406d88250ab619fc391846a80c3031c3bc80371586025c1988033074a374465d82011a9201846f28f1d1dde38d455984830ab2173c58180bb0a1a341c3e080791bb21e8c0ff8ae70b2e37b44ba896d14ce2f845498e410b36395c7308809074a38d405b87551d66083452d87d513d611940cd841a818f00cc0638cbb040207341778097066220241d28dd10d6235240308de5006e38d4559878b199e1b8c4b2845d12ea299c68380731bb237b44b68be11c82395c1988e351bca0e942a1859b11d23acc2d88ccf15863c747778559004631340528723083e038e14788250cfe3aec7308318814b30e455886b119760ddc15a80d9014a347a063c097006e3c74561806100660e946f28dd10ab202ec6ec8ded12da0cc471a8d491976080415581cd05de15fc348859717ae25d45338a930b362f8472085e11566341c24186b1018e00dc78e8ac3012e018426a8033074a37946e88559017637646f6896d066238d46a48cbb04020aac61c81cd05de15fc348859717ae25d45338a930b362f8472085e11566341c2418067156206e409480d9189a39841d28de51a92374410082ab039a0bbc2bf86910b2e2a4c7778e35016e1d54759841f09921c8c56b8502818f347c6268e61074a37946e8820105560734177857f0d22165c54988091dde38d405b87551d66107c4f58723056a333c22040978066031c4748a09157a025c48685930ef200dc70f8809074a35246f28f1d1dde2acc4df8005160601e473085970646036c6838eb31c6a0e9470f8dd11bca32ec10087c105de1d9c4ba8a67145a39042cf877f199e347c3588d111a4e1edc6ec8ded12da38a404487230ab60fa206dcd331a6a1a6c3ac8136818f38d470f8de500660e946a48dd119760804155803700c2341c0ff857f0d22165c1918ac31566025c58187c117ae25d45338a2d1c82167c66789bf1a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x87423780d307c201642fa813c80bb008455f8abd00462dec02e8097156501761d28de518722dec65d81cd157e2af4010805d1a0e09541778d4901fe165c238837f096622cc18880bb169a2a4c01181b902520364710807d021a3bbc2418ec710123984759898d0df201946e88dd9172238a47218b050b5621442d888250b6a3b4c773856b0666085c55283e70d7e3aec18c8bb10e46156c3c58c4d15ad017661c825516f632ec0e682ef1726347477782ab0afe00841bf8abd0966001447584710046120c76383a51bca38847308eb3131a1be402e8ab30f3616b411385210e8e04a4449870501b20b246838c4d016e34441608d2700f614cc140807d169a165c549873b0efe16d42388c3916f632ec05b81cd1a22349c2998abd157e00844c686f91dde1ac476383a5101237947108e611d6600146a4839101421e2c5c88819199e38a40c780831c862c140368bb110a2374418c882508563b4c11c405d85560bbc2bf8abd09662afc7308a3900d202ec1888dd105020c9402e40cd86a2066416889d1054d031e17d82450bee19e205ac1f1071102be578814a81431ac418d4099854a0a74289407f827e0982035c4d108ea1a4c086854100d60dfc045823d093601fa010c0211661025644689c480db09a411982a280432afc0108005014100860108b75000900861c78ab3157e0254036802104e61efa010c005063e00143f58ac300422824092406d907e001455f806d16ea11a426882b90c8a0edc2544095800a2dd455e806d157e134441f808d8c8a1d4a045c693015d01b655f8005014201b455f809880db001455c806d044a2acc045802101d9022e0028ab900da089455989210f3616b452d8abf0faa09fc4f58809012a0514244808b011a2ae4559879b000a0522036cab9157a01b405a8ab280db00145ba800515662afc55e834f1012031c2e7814511ee01b2063c00515662ae40f689ed028902d655f834f0f3609cc00286f9068a029c4df814503dd008660380208013002420780d881672e4471440af8bd6090c0a54099800a04745ba40919d8e37442418ab908e2347478e8eb312ca2ccc6ec8b911c52390c72b8851104a3b4c773891508ae1afc75d831909ba1c8c0eb406984d22af4229822b06962b0c259837f0942046c02880690eb6273c07b837307ad01ee55c8d1d08e20f4a03acac306fe374402e80bb093d01ae56187330bee156202ec3a51bca299c5498ec709063acc78e8dd91722106409a846d012223dc70f40458f36170a002c00516f9002606c841511150016002892f00e90016002837d000a15d402e806b157e2acc08984d908d220c4022809700122acc02e800500d6136445f824b082e01d452487d513d616242fa888d0cb2102c4c04079822611a426c8831082e2b7405a883f04f20262022c05d09b201ac002811308d220c42ba8abf1566025c002812f00ba044c2348b1907d6251c71a80790aea01ac55f83591bca0e942cb84d9179a02bc03d88310166031c0028575157e01d43ea812f040e0174559806b06b2180426c88bf04960ac445088a70a5608dc1bc82bf138615b402280cd000a111a066c80911c228342728102818f387c191859b040e374478d80d9199e2acc73086b119763b1c6a48b3902f230e44ba86e300c2390472b88510522341c0398dd9172238a471e8e530632215476985bb0da617042b28723018331341bb40b38c3a01d203dc00500ba01ac2ba807a815f001455f807500ba01ac26c841715f2111c5e7824f076d00e601c85d080eb39847598e3519760804002857500ba01ac56e8abf1a0e07fc6a484d906fa105c05a8ab3009603fc0478de5074a165c0898461117e092c2028809015e2afc1a78749153a2e0c1b486cf00ea13bc0f98450815f387c1918ae712ea04bc2e3809700f6081c0308e410b3e1dfc41f82791ba23444234888901b2120c3588ec701323c6c59c8bc51872035472b885108460c647298e3d1c522e446ec8205189a096204cc37d025e044c2fb88b303060af41d6407b957e202405a8a9d09e613641be841709de02ac202811308c2171c0978613110e2b340f8820b03be01ea03ac12f0c26221c39c406b96fa01ac002805d00ea15d45598abf012f2af4097806f069e02ba03ac37d09b208fc203816a80d70014223837d00ba044c0048a4b00d6002452580050aea04bc037837d00ba044c26c8af9157e2acc5e2852f00ea09241b3890f145101ae41f880d01c2266c5598abf041e09dc13c80750bee060c05f80290c0605c40354081840207341f740758382292c4048a0909be2984449824d0ee21dec1ee834105862474157854d0aa62d544ac85f90d9a1cda035ca4b01c229843ab82e30382224c23f824d0ef606ec1ee82c3123a0abc3f1854d0aa6181419e81590e6e072a02ec05d16f901866e88de5074a16ba02ec06b000a15d40598abf001200142ba806100ba2af41a78ab3012d017602e800915662ae43cd87d51496038409d405d9a922ae42388d1d1976080415585831ba21a440048ab300960bbc5c98975064a01ac2ba8a4b10121dbc07089ed0f3601847638005025e38d4759837d0906111c2e3820f1cc237941d28a6715260174002837d00d6111c10783a51a922ae42388d1d1976080415585831ba21a440048ab300960bbc5c98975064a37945338a930aea) (ReplayFast.packedGroup 6 0x37946a48cbb04020aac177857f006a37443488597010225d45338a93101213d477784f1036e001449084d109060dfc7308eb3117a0d9435080ab009e2cdc5e28042809f387c030826f172237643db8d331a6a1a6c3ac8646809b0024010808f074a379455f8b7d1a9232ec10082ab156600ac07482ef0afe00d46e886910b2e202427a8eef09e2009c75980050cbe26fc5eb897514ce2a4c0268289178a092c5b08abf1a0e3c746e88d49036e1ac4047811306fe134423084831cc20d9405580431c3e01841378b911bb23134027404d8012008404783a51bca2afc5be8d49197608041558ab3005603a4177857f006a37443488597000a009c32f8bd712ea299c5498d071a223c744df847109ea3bbc1bf8213090639847598ccf0e4a1edc6ec8b9117be12dc1378e2b0f221c8c022cc4d0149010e1a784ba806b2afc01584f1001204340db837f09a22acc00283510ca6032c324851305ee0d8c1b28035166d00ae0048b7d021a2afc1bf8079036e044c2688461000a20241d2802b16fa32ec1008abf0012008468381ff06fe01e47778d49011e379400280271cc2197c0748bd702822e8c2cb80750ca600e4066402b961e1e2c15c85051076101417b83090056192428883490c2500ae08988830056031a020c4050c25002600280271566002455c879b050e075401dc88d08fd00265598ab90f36260c2678abf00763744010848306fe06dc358800515662ae42d6879b08e234740138e611d66010427a84f103a6012c4f68eef1a92095432f8cbb05de044478e8b9312ea0c940648dd9065e12fc00484750d26161c0ed80d7022a2d9405584b105ca237c3a080431c3e12e42ad8809055a011466786e31805002601d83a515722afc02082551a922acc0e9804b022237441778b9312ea0c946f28a6715260014013865f1e3a32ec27a8eef09e2133c010806709060dfc0db86b10f3611c47308eb3019237645c88bdf096e38ac391855b189a341c4048921157227b468e8963005a1b8c16080b90012333c0d582ad0aae05da022ca1110e1010e1a78733015d0106267803b00420dfc0028ab3157216b43cd8027101201040ed89dd0fa204545b282e511b2231c0aa87110e06224a020c4cf1ba2120c1bf8ec70d622ae43cd84711a3a00142368e611d6637940208921074a32ec10082ab0b06010c55c865e808723dc6838e1f03fe2e4c2c581cd0b2e0c4419180610e761dfc6a485b501221b8c6678a110512237c02e4041901224843bb865f13e2149c05884bd0d6a0ab429d87cb0cd2241c48586470d8a195438b403b8042120c1bf8ec7157e06dc3588ab315721e6c2388d1d000a009c7308eb302d2010c229827f1dde133c033865305b6379401c804109e2074c02589ed1a92095465d82ef0cbe341c5c98f1d1a2225d45998355189a0114229835106fe06dc259822b14fa049c055803515e20e241b1875b00760132022ce1f00fa0c8c16782f90ab600b406c80fb178a0532020cabf1572194c01c879b000a2c8c55f833b06d20bdc1b1803506c900e605189d50c92273c0fa8777152100d605580b50fdd00b605b8963187224ec1a38cce804f2afc0138abd00aa388455e80271a9200845598aa91976080455c80e905de2e4c4ba8005005a202c01a86b1199e1b8c4b28b3306aa0c8c3cd85ad0a961d1c4f68c3904a60a1c1c884711a3a2afc08e8eef1cc23acc1bf80230252028402080d90592053c6e88c4d053e1cec511877f1c52390c683825b01123c7408588190e0a0d6a016c027157e2af45598693069e0dfc399803909a204342fb8753011600b40358077039d00e65598abd004e2ae44f680050b5a1e6c1bf8abf036e0d3c4c68bc513ba13c401c8a7709262d9403f403980422afc55e8ab3004e2aa455c800513da26345e28e2119763524074837f00823744011811d09663c74626820102220bbc5c98975064a0c8c61c8d1d157211d42418eef0d622afc1a78e611d6602640328ccf127625945998dd9065e12e414f80d901d604a2013c027157a2acc0028809141200e455f84b3008a13d44eb404586fe22cc03884fe807324842a68ab914fe0112013cc0700d22afc55e805100b20084559811309a2008c1bf8809069e00145bb80270512252c12580a70a0a041c0ba8173178a00e442c402789a2043455f84f5157a06dc1a78bc500da009c19c87630c9101b61bf82b90f5d009e01384ba80d32afc55e805109ea13c402c8ab3036e0dfc1a7898d178a2c3c19f40599c420e946f28255157e01446a48ab915662aa402581110b2e0c8c1778b9312ea00142d6879b08e2347427a8eef09e200840db837f1d8e2af4259834f131a2f140328059092629dc5878b65027e0ff2032c4731422174c31e810108dd017635082e880b332ec66786e31a92120c7108abd1cc23acc78e807300fa028405989b480a301445598b3880a30dfc55e84b3157e017455c809304aa2af402e8ab91a0e07fc6a4837f096622cc68f83a5101237947108ab3189a2aa40728ad301761d9c1dd8ba30b2e01f4191802106fe2af42598abf11662aa405d8cbb1dde341c6a48113021a1ac42418ec7069e38847308eb30f16333c15a8ddb172238a47218b050b5621442d888250b6a3b4c773856b0666085c55283e70d7e3aec18c8bb10e46010c229805100ca09c433d8a7d042a)) (q (ReplayFast.packedGroup 6 0x155c186818f00e22a145e28b29064e01dc01740af8aea02bc0d780b4815f15d405a8abb0f32135c057877b156d02be55d8219064e0c4c4e18abf0156289c57c8a750aea0a840578abb0f3200041bf8a2f09b61a6428883570162210c1178435156e013434a80b2816b2ad40268ab6816721ac3c085f0816320bc1ba8abb0f3211fc06287d30e162ada057cabb0f3205b44de86c90ee61b1c1938668815b01344b98ab4815715d45dd80a9956e029636a80a38aea013436c40218fc20082050cabf09ea1be432282a8811b0e1455f84f5011a1be201ec03d0342055a03fc15f0a62262200ec241003a313a00fc02d00fe007a036c2dd0fd900e60368038803f00ac10b4005957600146668cbb189a24ec1208ab51a92007a01cc7190071007e68f801e813309b455d8005156a13d45598b711295015e55a8ab30f3e015a04bcab50aae26dc2b4862b0885013e0d4804e80d301a40ce405980b2233437640959566155c50a8785125622e2003cab309a620d459e86a1077a001c0b040598dda25f47248e4b128a159447f80c2807338d470f80590071019e6668ab500d6019a00fc01f035901ae666893b03ca02e4035401f803e20ac48b40939c6a0cc4491401f989a0f0c00f8ab2808f0e947108a9b008d012e512804a806b0bd401a408181020bd2048c7f70072392472586af1c7a241449f813912f1023e37981fc80432acc4908020811715f455c408994220e4a03cc33100f101fe771807e810709f42524081848202744ad407f9dd2115a019cee7006500b6773802c80fb3af476740419526010203dca930b3501e61b8873a80eb25b4715406b898201aa039c4671579017602e8ab280e30bc455d40438502010a037c0ff008501ae55a8ccf00d501b671a83310fed01ae35883e880d31f9409240678ab6118c13a40658ace1312031c331118901260248ab280bb173c3cd86f680b338f41d2897880af2ad454b8ab2809f013c0ad405585ea1d9a028ce1f00c1013e11f825e809b001455d40279d761074013404b9dce115a023ce21157a1bb44be8e491c961abc2b2832908b21c8a022c2770c8a0cd2021cde5074a165a020ce410b3d00e67208e58806b02a42bf40339e36193a018cf1b091d00b678e864e80573c742474027852604841008cd70dc627e4688845d12ea299c5168e411cae21444128ed31a4e1edc6ec8ded12da38a471e8e5306323aec7678ee908ae2a94054857f0b160c94191859b0efe1d2c19982168043011c55a401d80962aea00dc4b1157100262238100800b2acc00d8005146a20240d18264800b00140048ac300360c7c55e876b16f6202427f81a300de00ca00dc027011e006c0048ac3000a22444a7401b803600b401e8021157a20247108ab3001239840c486b109063b1c7598031025e111c401889280372acc59b8e21005a0e946f281690b2e0c8c55e8021003a006c4048abf0d62009c2418ec71566002478d8eb3006a0084002876b045604bc179837d05be00ac2268063058e010201acd0704aa07fc3c58ccf19ae25bc5738d4916a225d465d8d491872341c06c8de51cc23bbc3c58ccf0dc601cc03e89b51c520be4060402d9c4200b4559800916a2008455e8809157e0d3c35884831d8e398475980050ed600c4097806f0f5900ce55f8abd0c6100c61d28de51ba2352412a82ab16a203a4177857f0d22165c1918cbb1e363bbc3c58ccf0dc6259422e897500c226d47148b9100e63762016cabd004208ac2298005157a2afc1a7876b07961eb2015cac31692114c343402780122b0c0028ab914ee2acc3cd85ad0a42009c26f82bb050e1c1404a4027800a002455c8027158600b2013c00500122ae45598ac314ee16b43cd85211a0e089c3a3802116a204a44d586b1197600c424182251c423c6c7308eb300562afc0028009044a2af4399822b04c6114c01c8197052a009a015cdd1189a00aa018c009156600842418e611d6620240028ab9044a3884561822714ee1e6c33287a51bca09546a48b5101d204442cb832305de2e4c4ba86b1197624844e984711a3a3c6c02e86d7199e1b8c4b28b3300fa0c6c5c88e29096e00b6018892880572ae42388d1d013a0aac2c183c305de2b9c2c58d1100f60c941918d49005a2ccc2ad8dd900ad009e2098abe80132afc015800909ea062a004c02b004e001418f800901ce28245598921015a2afc26a83ab034e06943848809146a07a435087f312b2191c0db859100660e140978ba7088e0d4c2af836906c60b641e84033831600ae55f802b09ea00240db811306fe13442308005004e2acc404804d0066224424d8b0f11260ae428287710ef6101417d86790c2606c44c487b10a6100ce0048021011e0e946f28abf16fa352465d820105562acc01580e905de15fc01a8dd10d22165c026808112ea299c54984f51dde04341bf821309a2120c7308eb31e3a341c02180a706721924626894b0ec60ecc6678e1f08be2cdc0198061014a3764511826e808700240108abf1a0e3c7404783a51bca2df46a48cbb04020aac559802b01d20bbc2bf80351ba21a442cb804d010225d45338a93101213d4777800512420dfc10984831cc23acc021824b0d9e333c0198dd917222f7c25b826f1c561e443918b370089010e0268d1f15662df40048abf005603a40108d071a22349c78e808f074a) (ReplayFast.packedGroup 6 0x2ad455d8ab30f3e155c30c803700022af43e48abf0aea0c2413683a51bca3524626809d005e090413c8277011a04442cb8ccd0102004c4ba80411c6a387c0308ab908e234746e880051cc22ad455d8ab30f3e092c3f380031d8e017c26786811a0e0c1438c8039160225e44288161001638f412e83af197630e40064017911a1eec65d893b002e3b1c02f84cf1a0e1a0418282fd0fbe024438c808710a225e412e8e3d001a30e403985bc802f2acc0178abb156a155c55c8635111a01242a34011957e15d40048001157a0014007830904da0e946f28d49189a0274017824104f209dc04681110b2e3334040801312ea2ae400a80411c6a387c03084711a3a374455a8abb15661e7c2ab86191cc221ac11482ad03c60dbc02e801b09b626843fb8c390022214468388850d02097465d87191536003200ac02f156a2acc2ab80691575003e0178ab515762acc3cf85570c3200041bc8699057e21cc07782ad077a000c4468105046100260178ab515762acc3cf855700022af404b84bd001228445508442801335240178ccd189a02041208abf0012341c573897500de025c25e838f00be3b1c7308ab515762acc3cf80011c3e2af41d285751bca0de449083091c6a09b432286811ba201840208ab91a3a00e438c84710baa21444bc8c3904ba38f400685df197500366e88c4d1566000470f8abd1a920e940178ccd156a15d46f2806b0ab601643918ad90aca1d2c00f85c11c92392c4a288ff12d6023a004cab3005e2ad455d879f0aae1e742ba8abf1572005c0048379017a0c240068015087200a2004cabb005e00ca002c4bd012d000600080210f55000661c8abb005e2ad4016857515661e7c00089830c5900066f28d49005e33340078abb003a002402a8975156a014c0028b4d1566252c2ec82850f3e155c62688091422278c4f78cbb140200d40218d1f125e3acc73083a5136e192c221887504f620a476380b90e32120c018823b00f21c8c3bf807500c62144000809300ca38844e4807f1585002655d800f005e2ad401f81f50f322afc2ba898d12e61eac011892f142200241a7802d035e0ec414186f9087a10e401580190f5900c66a48d07006100b60178ab514222024016843713ad00b6010802f156a260c55f84d703ea177c3d58a11125e002410f81af08760064404802f156a284455d85750e922acc34c802d10f6013c1564021805e2ad4028400f805e2ad40d78abf0aea0d3c55d802f156a13d40078ab90f32028c01086771566155c5d784490d5201141bc862d124a091c1a280a7073e203402485470fce1f8c11483db055a170c30c86f102aa29a416a83c880932aec0178ab515721e6433b8ab30aae1aa45d7808b0b4e020c06e4045957600bc559867308922ad42ab82bf0fce0122010c0a3157600bc55a800f15721e6455f84f50aea0e3c40484cf156603f408a804504960fd42198b7100420c22022cabb005e2ad40078ab90f3215d455f84f5156603f408a855700f6133c404838f01460d3c36788f506f218b40d48247068a029c099809f085210cc3dd84851382016c35c402186f2015a007c02f156a28440178ab5157e15d4559855715761e7c02584f500e201b45d38379092e021c1c7800f010a191402284d1057e092c0a182cd05fe0082025c575014e0262000c5b515b224bc0008eb3009500fe01789bb156900ce55a8809156600b43cf8449012900760178241003a2d44627401f80fa007c2414031805e019a016cab501110076017801c800300040168032801f003c55f402b807e15d2002c0050ae9000610b8031000200aa011c0231585007e000801e81330004050402d800200b204bc00117fd005e0008016811b00045ca408580020a9a03dc00103b101de1718ac280e30004529406d80020e1a02fc001093d011600087a08053000414d4011800214a2003c89515850006054804d000e2ae457c85750d962ad45598abf00022844256400f801e004413c868e800f2afc003857515f21b0a003cab700da2af45258abb00be029c0268af91566001c2bd8046800f017c55f8abb1566013455a8557156e01b455e8a4b005215d457c80a7017e0144268838f101a09e413b8001111a063c0a58045010a07ec41a81eb00e2009c3528435072608bc003407195760dac58080f906f22b22013cab50aae284404482ad004d01b62ba805f014e1344046405f809a12d2028cabb013501360178ab680830e946f28dd11c6a299c03d804106620142023cab3156a1e7c4048a11012e278a005cab502c21bac2a7806d001500fe22380fb1382017c28f402f809a15d2011c575004602d2013c0270be1008e0d78ab30aae2aec3cc8ab7150a29d42ba802300e20c9c02684db1012284407e8437085e009e08a871d0165008e55b880915662aec3cc8a85157e15d402680231422263403882850ce20c9c5aa86db0ea22af2011c8090aea02d455d8023014e24da011c57500462adc026803e804729dc0118abd14ea15d4517876d0a7a0cc4710837f1d66352405583a51bca38d476384db156e341c238804d015a2ad46668abf1cc232ec3c5834f085a080c04c808d10be036405d8dd11a3a2acc62689610e322ce449d8c39008e009a011c37f157602ac53b857509b602bc55b804d156a2afc3c58799069e0004011842d0e920de45598b39050a))) (q (q (ReplayFast.packedGroup 3 0x15d41848379001e110c2c8830706f62b0a002cabb000600bc55a8ab30f3e000455e80a3000a01dc224803a800b000455e8ae3157600bc55a8ab30f3e001c00284d9150a11fc02384390866057c50085ff0c162474492850f004d001e0008abd129d0016559802f156a155c55d879f157218d40008abd000e00ea001c02f156a28441c7802f156a2aec559879f0aae002430c8abf1cc233346268081048202740008e1f157a35241d285751bca0014007830904f209dc136808d1ba22ae468e8111002611c431a859712ea018400a8e3500820044125801700222afc2ba8009000a003c184827904ee023455c8015005e) (ReplayFast.packedGroup 2 0x1e1d88003957e02a427a8575156e1b2c000cab31576000c0528001157a2be40178ab50f3e177c2ba8bc5000a0df45718809087610bc54a80fd0ede009c01e811503521572002c02f156a2aec142844916a9000e0178ab5035e20240178ab5142200140008abd00062b8c55d8abf005e2ad4559879f0aae)) (q (ReplayFast.packedGroup 1 0x2af4559879f000d000e0018ab2800b2adc054857515762ae40008005157a00bc55a8799000f2edc4c1400595720024003400380060012004c0030045) (ReplayFast.packedGroup 0 0xcab70002001400182670151000e55d8ab70aea013455a86df0006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 18, ReplayFast.get4 done.1 0] = [0x40008040400a000000404000000000000000090008400000410200040000000, 0x40008040400a0000004040000000000000000a0008400000410200040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008040400a000000404000000000000000090008400000410200040000000, 0x40008040400a0000004040000000000000000a0008400000410200040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 18
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008040400a000000404000000000000000090008400000410200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008040400a000000404000000000000000090008400000410200040000000 (by simp)
  refine peel_all [30, 45, 52, 58, 82, 87, 100, 103, 170, 178, 205, 207, 218, 226, 235, 250] 0x40008040400a000000404000000000000000090008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008040400a0000004040000000000000000a0008400000410200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008040400a0000004040000000000000000a0008400000410200040000000 (by simp)
  refine peel_all [30, 45, 52, 58, 82, 87, 101, 103, 170, 178, 205, 207, 218, 226, 235, 250] 0x40008040400a0000004040000000000000000a0008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
