import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10a163) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c470881)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f821) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023c440871)) (.fork (leaf 0x1ce324638c3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822c4568a9) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e26c4781f) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1a632c61883) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2402803004003004)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2f45a895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d232462889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d22a452889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c69893)) (.fork (leaf 0x104177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x131832))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10915f) (leaf 0x5a034)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce35c678c7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d454839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2d459893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca354628c3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19e3346588b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722a453889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b45288d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7)) (.fork (leaf 0x1762cc5583b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ae33c638c3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762b45588b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c456891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847)) (.fork (leaf 0x1aa324628c3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11620c05803)) (.fork (leaf 0x17a2d45683d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be36c6989b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x73066)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043c861) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b232463889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x11b806))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227c4c821) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722dc4b837) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1da394668c5)) (.fork (leaf 0x1d636c668cb) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15229c52889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2444688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439833) (leaf 0xba56d236))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce33c648c7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622b454831) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xda19426845)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822f45a8ad) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d234464889) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10a177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x10d19b) (leaf 0x105603262))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1622b41882d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x10e195) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x6b056)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be35c4f897)) (.fork (leaf 0x19231c62889) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1722d44c839) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2d459833) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca334648c5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c234466891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1b6334658c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1622a452889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121812))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xde19c17827)) (.fork (leaf 0x2023045e8b9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2944682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x4e01c)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce35c638c3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822e45a899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa334628c3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14620c11803)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d452825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1b633c668cb) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762bc568ab) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x122894))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c457891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x19631c61883) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2102202402803004)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x12622c41803) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a232462889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62ec5588b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023f478881)) (.fork (leaf 0x1f62f45d83b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639471863)) (.fork (leaf 0x1b22844c889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1be35c678c7)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c460881)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x2023e440879)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ea1b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20230440841)) (.fork (leaf 0x1c634c61883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e2c45782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x640a813024043084)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b234464889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722c454889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69853)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e63ac71863)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x7e0ec1782b)) (.fork (leaf 0x202304588a1) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae33c63847) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1762bc5588b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1f22e45a899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xba16c2a853)) (.fork (leaf 0x1aa334648c5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5789f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2e45b897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19e3346584b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x87)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x134838))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce33c638c3) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x123896))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622b448831) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca324628c3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2ac5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12620c09803)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x19e334658c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0xda1942682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x122814))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d88f) (leaf 0x106605262))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3945686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x79072)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220438861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722d452895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d232463889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625449883) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1822844f891) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x130830))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2dc59897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1b63346588b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1622a453889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14227c1081f)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x85)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c698c7)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x10e1a1) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce35c648c7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c456891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xea1942a845)) (.fork (leaf 0x19a324628c3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1de2c45782f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d236464889) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1d22e454889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c177) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63d479873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1131e3)) (.fork (leaf 0x11419b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x72064)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69897)) (.fork (leaf 0x2022043e879) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1a232463889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62bc5588b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2f45d83b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f899) (leaf 0x133836))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x102175) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644a889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d6334658c3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722a452889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8a1) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10615f) (leaf 0x4f01e)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2d459895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ae31c61847) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca334628c3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x18620c21803)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d633c668cb) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1be27c4d897) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c631c61883) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345686d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2e45a895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b232462889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023e478881)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c48821) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae324638c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x114a27)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xf1c1d34211885a04ac1ff420f8ffa141c418420d8c4e18b40394207840e1e245a7420b83c6074a04ec18f031a01c204dc6010cfd025e1dc8b58812701ec28040878c6e18c403940858bc21b92005c0930416021c04b80b11a56026c0058cc5013a333466b8cde8017335c0428ce119ea002c686420b81223552049cd671aca082c0498d56841702c469380f101fa03a60488d52816303a410580c519ea02c40428ce28417342c0628cf119ce33a46848cfd170e33ea062c0b119ae337a05ac095199102c604a809d199d0256062820b041a02c405a81ff012908360f98ca08417076c65741ff98de148463841f99c26001c70a40059c9a001472741c19cb61fcc72e417382e62d3c78d83491e3905ce78d81731e39069e0d38fbb03823ee20d3c1a716b5034e7ed808f1fb902e67f180091fc9021604e8cd3010a076c05c8cb2813b034c0fc81f3013907e60ed8cb083e7326c5a88c9d029d07ae5aa8e3f0fa639020f2cb511592077e2f486e483b732a40a98caa83b320cc28441cf8002096c115822083973dc41ef8f7283931fbc51b41c78d0601820e2c6e316a1070e5ad8ab3181e2aea0e0c46d03722d5a0dfc45b16b506f64bc897b00e506e656e8b50836f12f418a41b58fa223a20d9c801100e01ca0d8c3c7079201da0d7c8bb16a506b64d48b5682072d5c1e48103074d06ae1008127028d06a635486a716cd069e7dc8fbb159a2d4a0d2c7f7131e28ca0d1c8e316a906864c3898500e5067e6c08d96819f033c5a7419d91d22f5c473419b87ca2d92068cb4f040203420cccfa301163e920cbcb9903a506560fd8166832703445a740cb969e2e0c06541919d6a3b220c3c6210fde05c20bfcf2901123caa0bacfc502e905e65a78201019502360468fce82eb02347e6417392be2d520b8ca37183a28d20b6cf7107963dca046cfc9011a3f2a0b5c7ef0c5628d20b4c06300e5059e0c281d082c7188451e415f8ca62f9c328415d8f92213a0adc8511806213a0acc4bd0986055e31081558fde28d20a9c56b16a9054612c825300e1053e2a88b528237099408d414d81061af42ee85d4829704541da41498106177431385d4828f076c5ce81d4828b239c60088e4828712dc0c6814303a104d6404884e825f1424431883482470dbc090c48308a9047e1948313023b0b0c162807082370974038411989061214388411781aa035c03b411390f621fc039403b80760ca45a6410d9fd63fea05dc0bb1c59041e05d8e2a820b02ec71441018176389a043c0871a8d03f60438d4481ef021c6a140f5810e3502079c0871a7d025e04b8d3881e3025c69b40ef812e34d2076c0971a6503ae04b8d308137026c68d40e981363462071c09b1a2d036e04d8d1481b3026c6894085810a3302069c085197d03160428cbc8187021465d409d813a328a058c0b1192503060588c90816b02d46424099816a320a04acc75012a026463340bf812a318a01dc551169a00ec05540bd81962d3a05dce210002388a05bcd1d0bd6347a057c7190e3e21d443b8b668153263c4c880728137343c0418d10812f34b43018d2e812734745c58d1e812335243118d4a810f34ec0438d3c8017331400580b9010a33dc0488cb3198233440058cf919ae3382048cce919ce32a45c28caa801702ec05e8085198602e465a80b7194e02c464c80af0126025c04d80a90122002c7fc8ff71851002e0058c368123024462240a98152313a04dc09b18b9025e04b8c6c8127024c63e40af815e322a05eccc519a902ee66b8ce4812b0254628807b18a5025604a8c54810b32dc0428cb88173027405b8ca4813b02e405d809d0132025463b8c7918e231946338c6118aa00dc62940bb816a321a05cc0b1192902de05b80b5015e322205bc0b1192d02d663f80028163323403f8c8e815f024c04e8c7a8127025c0498c6a812f026c04b8c5a813702a404d8c4c815302a40578ff71fea309a057c00b186902a60488c42813b024c04c8c688127025c0498c58812f026c04b8c4a8137026c04e8ff51fe6309204ec00b1865026e0488c408133024c04a8c568127025c0498c48812f025c04c8ff31fe2308a04cc00b1861025e0488c3e812b024c6238095012e3fbc7f68c1e812f002c6164095812230ea049c093012a3fc47f78c20812b002c6174093987a02465a48c3880172d14615400980122f1c005408f80122f14005408d80122f0c005408b80122f04005408980122ee4005400780122e8c0054005800a2ddc0034087800a2dd40034085800a2dcc0034003800a2dc4003400180022dbc001408380022db4001407f80022dac001407b80022da4001407796922d145b04073968e2d2c5af4071968a2d245ae406f8f42000a036c79f000501ae3ce800280cb173c00140638a86000a030c535000d017e299800680bb14c4003405b8a5e001a02cc52d000d015e295800680ab14a400340538a4e001a027c525000d011e2918006808713fc001404189fa000a01fc4f9000500f627b8002806f13d400140358006139c000402d8006139400040298006138c00040278006138400040258006137c000402380061374000402189a2002200fc4cd0011007610980088037084400440198132001200bc0650001005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d9212ec24b183a097204dc6010136014c343437d829e02aa1bdcb4f040203221a2c34506a20ca45a9886306950de676d8ef086e7018402a868880d301a403343499de23c0a0e3c055038d0d165aa834517fa0d221a2c86306890dc6100813d03a10bfe02682fe80af015c02381b886d70ca4189826104b6027202cc65300b21962071c0e306d32f7432a43679ed23dea1a4c86306910d8e1a1831086c31f4442c435b83e605fc04681f901d205d407e435987862d921abc05500be06e20d5c1e303550d563e487af12f20aa21a9c26d04ce02721a8c317175a0c4a1a7cdab1b7d0d361a28bfd06910d2e28483468693145c42a434790662fdc41a43458a2e214a19fc54b04850ce60e88b9103ad0cde2848833066b018432a43338a0a024a198c7b900b720c402d8838865f102c1084327883e0ffa062cb570f7217a4062422f96a62b6c1174325830a0be2191c75f063f18743ac431d8c521894039430f8a0e024a186c99316b60de44c48b5886170494144430996a6152c56d830796a61ee40d743038ebe18ac3ac43018e2a2f94388423386ce08ca17fc02f02520a1a17ec7770eb1043e087828885f70ddc1ba807085f307ec0f1812703b90bde5ad8ac712ee092217ac03102820a1a179c58304850bc64a08b5285df09c4139807085db1f2415441af96a624d40d742eb9d7a3b4a174ce971d5903be7368e808187030c07741eb9ba237920edcdd11bd507066d38dba834f369c6e04091812235ca0a8cd5b1ae504360488d6c81e7356c6b640eb81d607ac6d440eb81d6076c6cc40eb817e03cc6c140bf812203ac6b7409181b202446ae402b801e003403d804b02a200aa047c767011e24fc56c8b2c80f3124c03c4095812a33b405f81c11a05036604a80d9021a33ba0ccc199034d07fe0cc81fe83e707cc0ff42e79eda3e02172cf6f1efd0b8e7b68f7e85c33d147ad42df9e8a3d6216ecf0702090b6e7708ef485b33b7c77a42d79d6a3b2a16ace8d1d450b4e7478ea285a33a3c75242cf800a39e205dcdf101750b366f980ba859737246ee42c99b8e3772160cdc91bbd0afe6cf8db28017002c6c742318016363204ac231012a332a118ccc719b902e67e980b881fb3f4405c40f19fa63f5a074cfd11fad02c60588d76818302c46ba400b8162002c6bc40b58182357a058c23101d203f407880b5016234a2118c0c11ac5087e0608d6081733f5405c408d9f8e02320d3cfb7034d07fe7da81a683f33ec411841999f1e06620f9cf8d0331041e7c5810682ff3e2408341059e320412080cf17020105ce78a817f02e63c8a0bfc17f1e61001671e800481ef38ec07b40f59c7203d2077ce3501dd02ee70180ba81db380407640db9bfe036a061cdfb018507ae6ca81db9afe03ce6b580eb8122356206ccd01017d02460e0809101e603ac6908cff01b102460488d4c838333ac086ccc719b10266630809881a7317c04c40b9821a02e40698fe0817302e47f4410d821a07040698fde838302e47f3419983323e847c98f98833306647d54107820e3e7c7c98f96820f06647d44105820a05cc793410582fe3cd2080c10102e63c92080c17f1e650016080800503d6392a002c0051cb104060e08e6681ef03dc08081eb1c9104060028e5681ef070473240f581ea03dc0f58e4681ef001472a40f58382398a077c0ef01ea07ac72240f5800a394a077c1c11cc102ee05d80ef043e3842077c1f91c3d03b608380ed043e383a076c1f91c39036e08280db043e383206dc1f91c35030e08080c3043e382a061c1f91c31030606080f7016a349407740c18122354205fc0bf01ea03b406d8d22817f02446a740998186076c0f980c1013202fc0ff42bd92b62d5207cc0830272043c07c42bb8266082a115c08306c603fc07c4221800208ac1b08220857325344ad8318856f020c09b811101f1048e0918b5a856b074c5c981d685672d6c22e8bb708b1032e06580ce856311745ad42af88aa2d6a156c45f16b50aae1da8b58800f001c3ca42a980021e92151c9cf16b10a864e68b58853f023c264429d91c22d5214ac00104410a46001853685170e8c5ab4289810603e2044c08906b5019e03f8066816702cc5a640ab81562d32056c0ad16990a1e03d802a850b0eac5ab428387422d5a140c3a716ad09f61d28b5684f70edc5ac4279877e2d6213bc3bd16b109d61dd8b588117022c21d426f81061752134c8e516a9098e46f8b5484bb2adc5ad425795762d6a004c009166d09465598b5a849f1b945a8424d934e2d5a125cab916b5092655a8b5a819303245a7424788ae2d6a122c5ad169d05160a28b54848701fc2a242418b4e2d3a11fc5af169d06e62d48b4e81c7188432b40c596ae06e40d640b581c603146828d0719fa33ec66b8b4d01ba339c6768cdb198a02d2062c0c519ae336c66280b4847309a4137807083872d6c57686c7038508de1968935062908d66bd86931af908ce1b48070819b03345a741ff83fe31ca0d3c1a71f7d08c60d38fbc818b031467941f383e6327a0edc1db195908be5a987b9128222ea116c42f08422d92114cb53065a1ee446142279b961c846e642259dc623d477242238ef6144c344421f9c0e081c702421d9bb2372c5cf8dcc84373a444328e92843312e40ee4217862e2eac188421591e223b45b3412182422d6a109cb57045e) (ReplayFast.packedGroup 6 0x10144e58096890f36441e98d92890b0ca418941bf96b606fc157447d86520c620f5c3fb1ed1030e0f580c288ef07f409981e3096e077223ac34306290c661a1831888e70b1c18840d9998a0362238c51f12b2216a237c3f11d1111b63a78de088d71fdc3fe8072837f2ef40df44698d6e1ae403942b785f60ada137c63b04dd119609c81410239118619d832106290e0606d8dd51bd10a2e07f828a81b70e0406d40c38702030a076c38101d90b361c082cc81770e0405d4233846610241ff43c180920a1a1bdc1150781021e5a7805106f500a601a80290a3e021a22fc97b08550e6e6ec819b044e0e6a22ec8630a120d1a22dc8ab1152016a22ccb5515ea159c14e424d915e22ac1264457900a147442744558bd62d421dec5170d1e1a0a1ddcb1d019b1aec0864081810203320a5c6b3077502f65ac84310295028e56d83bc80972d3c1a1804b050e028c05e43819bee0fd46fa40b1870202c42278d70816302c46c4444f9af635f45cb8d6888972d5c2f487b9049a30540d643838ebe0e0a0a5cb590906052a224c5830b0e01ca14ecb5504c6303414e4433857a0c421f7c4bd027a07720cbc1e3032e0752043c0870cfd0f7e3e98b5485432d6430082a0859722940d642c185960b046e58dcd1b862e7c6db42e1830a0f7a16fc5830b0e02a201ec3a900f60a1c039850b0079041608282e081eb041416f40db81b603d2060c0c11b110e060588d8a85c30fbc170417387de3d5a07bc1731dd23c02002c0f70702001473d442f81ee39da1f8c0f71ce905ce0b983f082033c14080440595f62d521fac76916a10ed61fc81d504020ed21b5c1bd0865005600a842e805b00b420241c5805207120f4c87d07e9034e0f181e901a6194a1aacb9d06d50c963fb835485eb12e419242f38d72152c179426584ca0bd220ec0490839111635b85dd0c4a09ba03ac14f168a01d20a8c21f02a10876358821c8883081c0fe83d4887b20344058072882f1ee44184413882e104c5b2443b831e09745a8424b95de092a21cc6bb049106760ce8b54886f3c0c0804435809a0a1a219c073010e17ec357842a885f0bec14a425d96b621f456586b304b9109643e842488571784137442796b612e40df442581520fd656586b307e905260a4807281cf2d44073824e877b2d443b485e901ce0ef219fc33f16ad08762a5821c88470d0c18d4149805200943578148883f142c41842dd85ba0b7a20ec1290751064e5aa822516a503365a780cd16fe064a207ceed081b0fc477f817282f32d3c0288178880f1ddc3ac43499db60d240804405837a1ec415444039d222ec474944018a3e214a09ac7d102690ff6096813100e10cfe2f481ac838b044c19f40e797de0712070c35901c2039c0d8439f9b6e089c6df8dd481b32d3466b80d8848722344488072843b22442b382428397101c1cf419b9bb608746db8dbe82fb3dc47b981cb033505ee0bd817d16c90fee1f78f5487f3163c2c6807287ef253413143f595de2afa065c7770e15011602280ca87e71aec5658abe83cb1f3415441b5929a06d2037c06f16a105a630e865880df1aec0f24043808601bc0b443cf84363a6a193c401064d0e0e2f48652821b1dec19140d9812a03641db8ce6816f161c314851b061d026605b8d690132335c0868235033d0d6e7cd838285e33e6c1ad42dd85e20b720b9c2f102e5087e05b821e81870e0406140f5870203d207bc38101ed0b3e1c082ce818302dc06040b5816e02d2048c099016e0242058c0b7016102fe05b8099017d036605b809901b1025605b8099012903ae05b809901d6370215fc00b057d07ce7cd81f283333e6c0cc41ff9f3607fa083cf9b020d05fe7cd817e85c30f3c17042df879e0b7a080c2f1020104161788f0902090fc61e78f4087df0f3c7a143ed8f762d4a1f5c137027601c2044c2a501122d921f2c77b0c6a1d620a7c14f16a10f8e12d826100e109465ad86c715de09421f0c12d04150f7e0fe81d6854f026405b80bf046a067a152c2a5054e2d921edc94d125d0f66286850301250f563868bef0e150f4e35a8b50879b1fbc51b42318f6206b2005c0b704620f4c6b4816f079a002a1e9c0c1001505be0b78d56879f3cdc1868f38816f02dc5a8438187022d4a1e6c0b501610f1e2c2856304850e161008384876304c41d843bf8266109c1ff43bd83d2034c12743bb95da260c55f43b980e6021c2c4851901250ede67e80dd19f50ed65a783b38b0a162403940e38d1e1884071414980e606842ff8148871f24d41c743b180960ea21d7cb1712ee2afa1d6caef15f60ab21d5c073041a177402c43a9805e0a1a1d3c05300ba06e201ec5dd0ca500de01e803704810916122804f048109765ad8aef04b90e9621483fe82bf17a40af4295847a0a521d1c46308c10e860f1813303a90e1e4318386873f10045b2439d9ef63df40b68f5d1ecd0d367b38f76812b335c04a40d38bd22d4204cc0d30a1602620b7cd7b02de35f213bc8630699025e5ac8097175209da19ac509066a0d2a1b4c3690cad0e6e6d18daa8733218c1a543978142033a1cac1f7040a0d621c7c7bb00b50e36136826700e10e2e4298bfd10a90e2628a8852870f14241a3438583c6049c0ea438396b23d7c0b682e31ed23dec1ad42f19e160bc478643819c5e1eec7184359878a0d621bfc1e703c2))) (q (q (ReplayFast.packedGroup 6 0x184186836516ae2b6c19f4061896a018210ec58d043907960f283df01790186216822f00c22e9409e83fe869b2d647af816d0699018603087f9071d0186117842d00c22e9409e83fe80c318ac5a6822f00c22d3c117832f16aa2d443af85190bba140c16382f308d60cd2281c36306220af45aa83ed0eee15a42814061865e2d443af83ed08ea0cb4284865500c220ba28cc22f065e2d443af805887e70b1c17982fd01060474184c04d0079099609e81fb030a0c9c13283ee85fb044c1f9422f96a21d7c5ab85e90c5608bc27e8058845f08bc5aa887916ae0fb45a885e915b606b449a83ed0a1a0c22117cb4d16ae0fb45a885e915b606b41178b5116ae2b6c1f685e9035a288c5ab83ed16a217a456d81ad12f625e42248232845f2d3c1b18475058e0cb4117854b0a1905060a082fc8a2f1d640a0c587037904e60a0813887bb0f7404541a9835219521b1c26b06c5098e5aa856915ea098c3bb84d100d5143610781bc80d714241ab8245068e01ac224450386a214241ab832d105d140605b811287b30f6403944ff8a420144120437b89060dea27ec41104210f260a88235096103562ef81ac81032d3c06a808082172d6408583c9012d04e609c807089f721f45aa418b9b4236ac0c58b5089f312ec58c8b5a89ef375407644d195ea134226ac3f109a900e601c8329015913d674f82d681df39f410d80ee89e70ca4189433d86420cf418b44f186420d62277c207067113b66d5839e84d315a4134429584ce0a5205cc4ad06f9023604680b889d71fe458f8a34834709a45fe81a289d32c7c2c584a889cf027414f43e985b20fa2272c1f507dd138e024811e832f03b400241019dda0402099c133032d13862178e8889bf3bbc08044dd90c6145c1c5418b834e1062091c189024503f60c5812281d303a407e44db873e036a26cccfd0b7e33ea176c97905d90a7e0f18127053d03ce04a80f289af16fc05644d59d12134e74f849883a70b0c16281d2815700e419480aa8433027410c44c5969e16fc28a81b8810b2d4435b8084816702cc056814f045d0a161428b56892b0e2c023834688f72bcc23d43af87fa051a166caef075d0ade08e8216852b0b0c14a404b84da012a009c18d00260ada002c2cd000902ee05d8004859f0b3416740f181760b3a046c08d01e103a604680e885af125416b44a5892a3b1a24cc4951d8903060608498816302c424c40ed9bde03b224bcd87092d0ee621e83b885fb0f4c17e42ed90f60bb223bc18508ed0eee2c583ba805b009c01641c58046071200ac0110029117e1ae812b08160e920f7c3f503dd0f1e44383c683db12940f6428392ea0a0a098c6af08bd02de3f880b6805704c401543db83421312140c28116ad035e49a83da808b2d3c06b804489a317fc06544cf99fa33ec2df40cb8ad2032a094c261025102160428b5089231ddc122447d84aa0ca423e8bb708e904a6094849087cf0f9c7b8448795ea1dd424344cd8d5a1d620edcdd503b507f60c281fd0431132e5ab87b903590fa676d83e8899325341b044a992a212a2263c4b9031a0d4c08e8310898b11ac2538072897f07f40c2833889372bd42b48781090f18041ea4467969a00e40f180ac86b70fec1ad428586b20a1221cc30d06be10e220cc2271ba900a63c08028850b121c13ecb57050a2e2413e417b82f601da0f6c41908ce07b214fc20103b907b619581ed053d10e65ad8b190871074e1fe81d2839f0f7c0e743a396b6061425c81be82e705cc7b442838d5e0e8a140c281177a0a0a1e7c3cf093512be74284ae805317ec01440e581ca03821d8c26d076112ce6f680ec8963361424b43c78a960f1a257ce9b0935067e079819e895b142c01c8830878f1ac41e3442b946e2fb451d41c98fde07221f3c3e71ee50fa677882dd086e0bc21b3c19f03810cce6d68db7073e36fc19940db9bd2036a178c2e307f60d9c17843e787ce0fa403b41c992de07245f68a3a874717fc215426587460dfa024c04904c912ae315849e82972b2c0a544a9926a1fe4497445b823a0c42114c32915b608bc114854b08d6116a1f9c07305e7159417942e993062c6457583f281df03bc17444a78f5a0792251c6af0d6201ca21ccb5b159610e20efcb5115b6077a066cb190199128622a8652893f1fbc51e449d840e0742073cb5115b617a4073408595b6021222fc6310bf6117a1b5c51d06d50bb63d882ec891b1fbc51e447b92ba002202ec04f00ba1a0a1d1c47b07450a861508b58891721545e6885883f307e45aa4433929a10ca0fcc7d103f10ab65ad846308f20ab20fccb5512b215a457a829c82eb07e40ba448788c6119c5b24099998a121c04c42a7890e3314153435b891a0d6a178c48d05e10ba624582e885af122c16b419189160642048ccc5012102fe66280be812b331404a419f890e067a075c487198a03aa15fc487057d002e243800b1b3e36d2046c48d011905d624681748937122c7584499890e367224bc4871b3512562458eb2848f2d6c1568b9b048d00ce1a18310805700cc015449381fe0a22150caf50541124601983c0849f1154127448f874a2d62199cdd71b460702181c50d0665076e0ed80da84671ddc35683028213046c11940fb821203ec1444403880639f2246cfc1080a3f0a245cb531d4e2d544408ea8833737140cd44898c06) (ReplayFast.packedGroup 6 0x63c08d87b9030621e45aa418385de0c4c3f7886301f220e20c0cb5316b621f45aa411b8822046c114415b96a6056c0c28b5b039a00fc5ac818303021d5c3a682ef08be2d5c17b887d16a9056e25e82f9169900fe0e184b7007e061417c8b4c807f1d345aa803f0b0e160c268803d16a500fe1088b4d0ea6070c25b8b4f16a22d5c1418295031e06345aa87d105de1074273800107f204745a9843303e2056c22c803f00e508460e18295031e063417781c3096e2d543e882a103860d942058295031e06345aa84b7169e1f44513898705de2d3420e8211023a2d4c2198459007a144415442a188be0a82154c86310a50a560e184b7169e0a7c5a641c396b6260c3ab81c316a50a2e4318388850f0ff4105426d8ad200da134c80105d9093e18e865281532c64054824e845304ac1d240c1818235ec05880b51aae2e546be41cb8652072a10cc22916a5062612a81888023004410c41d3976e074a132c8790951095e44782cc80db21e4036403980722d32055c0ab1699094e43d84a684a321f4174424996b6095c60982488443094c110423f847e2d3a125c26d05fd04ce1ba8294802721fc179400f801e004a081cb571e920d6a072c1030069038625e813281bf1aac32a402181c2039406f81b08037008400d80e083e312f40f8408f86ba12f4135808e83e309ac01941ef90f213a20b2c16516b5037612080dd0b6505961258c1904a101e60f7807903e1013603883eb009a0592110c23d0441098e58c83e4849f18ac519413982722d420cfc235096103f66b48d57046a067a03bc0fd15de0aba01acb59006a01da0dac41916a101f60da8b5480d301f4034424785162d5a119c77707a908be3f6845c81ab2d5c406843d037a03520f2c339031e079210cc3eb086908566d58dc5073507960f183ae83bf2d3c1a180868397250402d41a986fa093a0a2c18b01d903be73480ee81f30cb45a640d796a2152c07340a596aa2544134408f88160efa037c46b005a01ca00ac26b002901ae0358b5680c3162c0a04035836208ec13c4015806a2d6c5a88acb002a01841258b5480db1fb406b4061806a13ec5ad4035806a1ab45a8403d82260f6a01ac03516a204f40378365096a0cbc21683ff081218ac49a875f0ff20cda01acb4d096a04f401a8b4f00a20d8c23a8343058605e405280a7050e080410c4035806a00541198b50806b2d5409e862b0b0e160c5a8875f007a018416383f3006a0f6a030c03d096a11842c38b5500de10b41b2813d07fe10241b18311057a0d0413284d10226098a01ecb5900de10b41b284b5027a0ffc2048b550c562d443af8587007a0fcc3fb82c717b20cbc00a8061057a08dc19b40618fee023c3af8b55028a01b423d80f8807b01840378365052a005425a862b16a21d7c23085830b0e2d54216813d07fe1024193831106a20d041968425055a072c1bf81f507de0274026803d050e1fdc3d6841e81fb2bec5aa406f96ae2d4407e8b5b0d761d7c0378adb0bd200544bb82cb049103f631580fd16ae2d4456d836f08962d6207ec1a901fa1ab45a840fd96ae2d442f4875f01fa016425b84fc81fb03f45a8875f16ae077c2a587b9126a143207ecb510ebe2d5c0ef8b4d0a9603f45a7847d096a0d0c3dc82370a1906a65ab8b5115b617a43dc81ac81fb2d445ab80fd15b617a45ab8977099505063bb84cc81fb2d3407e8b5516a20bcc5ab8adb0bd21d7c00a87b9035a18ac3bb86ad0a2d03f65aa8b5b096a0b1c43d887f063a2d5c5a88adb0bd21d7c00a80610f72112c0d68b59061a03f40a082af0d5a2bec280419d83220b620c4c329023a108a09cc54b03bd048e3af85e90cb103e603d819c802b005458c8b5a802b2c7c00a407b91e206a200acb4d145600545a7847d08b9005658c801506ca2d5c1b78b5916a201ae56d844a802b09ac27c8015085a01ac204813d07fd01ae5a8875f002a09ac27c84fd0c562d5c2f48058802b2d345a8875f04d613e4035832f16aa00543158a2b1616288c5898123027211940f283f300f6141c08e8653031203e209cc4f9002a01ac5158b0b14462c4c091824708c609ac1888341067609ac09e8327030a07ec09c40f988aa03e20f2c7ad03ca0aa209cc37f03b9048e5a8875f04d60cbc5aa862b0272119409182bd042a0af42c382370611085611b83090a360c3a091c6ad16aa15a43bb8123058a0b0c3af814507e601ec2838071042a194a091cb5902461c64180413996aa15a43bb826b065e0c441178b5116aa0bcc3af858706a20cb409c430987e61eb402d421588aa004a0a2c7ad0f920aa209cc05b0f5a0eaa091cb550ad22d640a2821510ee0d2a035cb570f722d4456d85e9144606b200acb4d09f20b1c1358485144609ac27c82c706220af41b18b5516a21ddc2b4806b16aa15a427c826b0c56140c197887b058e0c4415e8341067621fc5a8875f00c2005415683d116a21d7c22485dd00b101ae5ac8af5053a111403540fd84d6005409180fd00e204e418444458bfe11121e8c77704d610b427f813d07a200f419381cb013a0dfc272450396ae2d442f48adb0f72288c0d6450181960194280423f847e2f640dc424b96b61b1c12543d1827a0f421ebc3df05390f4625e83fe848b0f5c1e88b64835323b428481a880c32d44030825d16a908be15e8343048901861358b5107da)) (q (ReplayFast.packedGroup 6 0xfe6ab80b501620a8418f8327028a0012015c02b00521d543a383bc805702ec5ad8029163e0bd40158b5b029a339c5a78cd701b2087c0cf8091099d00ae06c821f01620c046db831d02ca065a014c02900561d7c021862b028200fc0ab40438056335c06c821f016202ec5ad8b4f0612067c6d8804304a611dc0ab404381762d6c014802b169e053466b80d9043e02c4184819f063e080409381e3000a0a540ee84b70c5609c2015ccd701b2087c0588d5707920c7c02186ad0055010e5a78ce9076e0a9c193818b032d00ae3bd83230b06161c2c580bb16b6187401484b90fde010c0ab816305162d5c12f81cd08120332014c0d9043e02c46b48d71033e0c7c015802916a500ae04c83270316065a014c02b016e2d54014402b81d600ac356810c8057018405d80d9043e02c46b48d71033e0c7c5ad8b4f01320c9c0cb802b066503ae03080bb01b2087c0588d691ae2067c18f8b5b01d6162c5a78099064e065c015833281d7095405d8b5b09720ca403081e3062a0af423e803916aa1d14075402b8056078c25c81fd025a0622075cb4f0ad216fc0dc851280c302ec66b80d9043e02c46b48d71033e0c7c5ad8d5701fa1d7c11a861d064e36b40cb81b502b2018423e8ce701d613620accb4f19d20edc075414d806212e414f84e705860d52076c62b1469038612f84b509c5033625a84650342123a063cb1905be060a05dc0ed02b2031c6738095043e02c4070830101761acc5a7861d0ebe03341948b4f0f0212f45aa82f90ad20af4347850906ae144c14885bf08cd03360668263163205340d284488177378405d84b304a636846d740ed818e03846738095043e02c41808db71aae0f2418e800502ca03b20acc0c719ce02540708b4f043e02c41808da11b5e094c00284b307763782070c0c719ce02540c380e102b2187419640e181c2378410f80b11aae0f2418f8db1017612cc6d0821482b30c340638ce7012a2d3c4c1897716b22d5c06681871bc2087c058815901c2097c11980fd05420c9c18f8336819b0b7c06640c7830e12f4197830d030e097c4c18b5912ee2d5c119898f1322031c0db84491b420afa0dbcd69018233a404a821f05420c7c6d882d1000a02640a240c7865e0c3414182d3030e097c4c18b5912ee2d5c1198a27065206dc15e83390802209c06680c702350ce66b480c119d2025410f82a1063e36c4168800501320512119c13d04650a0e19783390506355c1a4832f06720c3430e898312ee2d645ab84eb027a097c1194349849e03641e44283870a1acc58e875f024e078c4c8898f076a0a0a19ccd6901820ce41dd8ce9012a087c150831f1b620b44002809902890ce612782a101b2087a127c24f1bc20c7c6d880bb0966368410a4337896602ea197cda1030e0afc30e832c857f0afc6f0824f1b5e0b0405d84b304a608540708d5701b20f22196cb19093d06de12f81b6806300c409d826107810cae04a821e864f36c46d6819a84a736dc1138252863f002c6d882c0863b36c46e1839a86132d3c67483b701210c066db800b05920b041138da31b5d08ae088822a8157078c05542ff9cfa3a141e741039e920b6c16e834902050be6194825f06290bde5a784490921015602a884e85e7218c24a42ed92f22d440de846903e108f61948422817b2d6411e80bc85d325bc51b424f8162036410f414b962e052a0ffc25f096a0ffa013c0270046141c127410787ea1d7c0eb408d83fe041c0ba80e9098202320a6c5fb02990b4e194825508e9031e25e81b7018e0e82150cd69046a0a82168cda104290b3607c83508597020c235409999d22d3c5a683b701310ade3e8845685632d543e883f6855f0b4416984031d1105761a182ae8053004c28f802903660572094c129056d0abe1c6824b08b50ab63f784dc855301441a180c883030d0c26340db9bc2060406d42a19ae212c214ac18101d90a2e1868a3c85071dd418f4273865613c20aec95902ba0bf2138c803146909b60138b4f0f020ee44a8826c84d71e042b483d484a7370c6ec42499cfa086c257405580aa2162031c06316b508ce20483a48423101457782b082bf1d7c0af41f196a21d7c09c41d5880a2bac0df41cb90fa2d4a0e1c233093a0f520d6c98504a50046018801083472d3c28f89590f0215a40dc41838d8e101a0c0c18502cb2d446d084ec80c725dc031415b83462d5208dc6210d1e0da2073cb570bd2083402c40cb840e1dd40ea4085831a124a031cac90491010e0de848c807f2d4c5aa8b51008600fc5ac84bd04ba117c1388063007e2d6402184bd08be09ac3f989590515018e5a780651699010e25e804316ae1d5c065804300c60b0c0428b4f16a62d442c18b570b0e06f43dc8b5515b606b42f083250891032e0b28b54810b2d34032c4e704e61072031c03f16b22d5c0318b530e762d5c5a8858b169a07343dc81e30fde218c0e588350a160df40734063969e2d4c1b787b9169a0a7c0c6818f0236060c49589170661010e5a9804310fa2d52021c1c3169e162c2c38b4d16a60604163803f16b20dbc25e8b5702b61d3439d8b5115b601945ab8adb058e12f4031818d031e0d5417783130f7206f407c81ad0bc2010c02d4065855e2d5420280cb0226019404285e1114a06b20e6c25f0909070e5a68b5303020b1c01f8b5906de12f45ab829f031a) (ReplayFast.packedGroup 6 0xcac07582270592368405882531cd20b3c6ab80951b5603cc087819105b20b741718dbf04e2040c76d8f831de210dc1fd8f691ef602341a68f51081a3bb476b8ec1049239c40ed8cd7017d01b60a68031023a003c28484a0805b00245ab8b5906be2c4c58584c30d5a2d3c5a98b550fde1d1c016806d0066077c1a9815300ee1c44057834a80db33a4195802d00122d5c2618b1916b23684058825316aa2d4c5a7835f1d6e3ebc1db8ef900de0a7c141843b00da3e0c766806280df39f410d8db7065603ac11382c91cd22d5c5ac8da10162094c16782d5032205b47af8faf16aa089477c8f491aae02540378dab1f0603cc6df82711d9a0b6c76d82dd1de20b8c21b83fb1ed23dec046834d1ea210347768ed71d82092473881db19ae02fa037ce7d043636dc19580eb044e0b247348d57012a03f412982cf05aa06447d78b55044a3be46d08dab01e609c4766810280db102c177822880c739f410d8db719d20cac0758227059239a416782d5032200245a78b55044a040c1388cd7012100b65a78b5508fa00b202fc36110c500b63f78276804f1f241d54009852207245aa80630972017c5aa802d0ad203745a981ef0026002435687b916b206dc218802704962b6c031806d0ffa11ac0de80830bc209bc08e84cb1366180c10e831107960af41eb81ac80db03e4198405f96aa018c25c806d005a03745aa8b5303de004c0048027036e092c03180c9062601bc2b4877703de0c5415e812300bd01be165811c805b2d540318b4f097200b2036cb550522018c0168bb7097606dc0048b5300da0c62016c1b700122d4c06e802716aa018c016806f16a62d541488b1f00d901be1a1824b062211cc08e8083043100b61a182370f720c543fc805a80132d4c5aa80090c7618f41118b5500c612e40138b4f036e099c5aa824b09ce018a004cb5500c603743f981b316a612e43dc8027036e092c00487f301f20cc2004c10b0a1612b449f87f3068e2d542b4877703de004c3568b590862018c064835111020b1408e82fb0106044401683df0556101408c80af12ba2c4c004402d805a024c037410b83660a445aa8b5300261fcc0858b5516a606cc0f786ad036e009c125806309860d4408e8b59004e2d540318b5315b6078c39e81a9001d042e0858587060508761af848907260eb20d9cb5500c612e45a781b704ce009c1258b5509ce018a06ec1b3004e08742c581e30eee2d542b4895100c600e406e84b9019108765aa8063097206dc12a8b5500c606cc064847d0652009c18a82bd024616fc23341b396aa06dc0318b4f09722d5403182550652009c12584230586139a036c26900da08744bd81b283e31fbc431838a836f2d543f782768367200c58f81b7048628e205ecb5906ea02f2091cb4f0ad208fa013cb550c562d4c013838304d2141c23440278c56048c2f4802712f61984137402785222d4c0d985e9004d06ce31581f1036628da0c5ce690315069e4a681a685232d5414884b500c50a465a9801516aa032443187ef0715017e02f8057068d090e31e8243064a01ca10fc21f16ad0a2e162811d071a10d2141c18d007d03ce6db822701e509ee05f81da84e339a473e821b09a9062e738824882a32d5c5a987b9126a016a05fc0bf031501c60a2807102a103ee1bb80fa84c718ac5858a34848f0504123823d9cfa138411e40938892024a12cc0c31ce63a141e742478322040a11ec21b09a5018e5ad86bb00c503265a980c916aa09a41e981f106d508e67d782f0819303245a6851f053e2d3a064c75f0bd203220b1caf50ace058a003c75b0ed61c6400340278ebe009c176414b963e01b61fc806c825704ac0a5423586be11940ffc429081207fa119c413011505a66b8816e80c72c6403140c98cca05a200bcb4f06860e3400b80c8821706f45194035821600d2115cac904ad01d67388074808f014c0238654844709a417e4125802600f203ac12500e9087e1b6824683fb063c0c6823883bb1a3c1114197832e3d42071c50901c5073623f847916c907062358416836f18ec51941b5943e0d1a0c1c5210305015602a8b54835b2d6413d8bbf04e902ae0558b4c82ef05dc1ee415984be13ca048c3b7012205bc27b82951b7e0a7c6ab80ba829710440ff407989ea01c40a5407589a60564038c4031d0901165a783430089007600880708033006400e807900e9069e15e82b9176e0c520d2cb550ad205920d0c20103a1067e5a88227070101564a6805481bf142406f4197881a064c776416f896205bc04a418b86ce05bc066418380a219fa0b2cb5512b20a720b1cb5511220ac2079cdbf09ed025604a84b1092e113c079415f86560a82048c32b01210566750849882a33a84252414b9d420b5a0a2ce9f0949050621782ae824b10bc745410f87e20aba060c0c11b5d04360608db08017030400540b1816236ba07ec0b11b6103ae058800a81b30a9c0d340cd854e070205dc2a71b59025604a8150813322140a5408584aa08f2030c2a9169d010e1b6808480230964008403f824a08aa015c7f7035900a60148b1f005602ec5ad803f0652355c05a80b1001600a439e875509f2010c23e825506a2339c16182c51b42025428483eb002236bc1e4815f0ca6047c04e82c11b5608545ab845506da065c087839e80872d543f78276807f00ac01f80d901f9)))) (q (q (ReplayFast.packedGroup 6 0x13201ec21b028900ee5a98b55044a3b346748007169e06ac6ab8095049e378419580fd1b42085425980471b5639f401d82e109b6138402182d916aa001c6f08ce9169e06ac6ab8095065603f46d0821509663e0c015803b1b560b8426d8b53044a3b345ac8b5702da3d247af83b71d6e08f41bc80f505c6009c074802502fe3dec0f581011dae00f47604043843613d201ecda11cfa355c66b804c8077001c09d813716a600ac5ab8f491f0633a45a781ab1aae02541278de11b42011c1db81bb023a2d541128ecd16b205b41af8f5f1aae025419580fd042a12cc6d58e7d0242136c75b8191047a0b641bc80f505c6009c074802502fe3dec0f581011dae3b0466b804c8057001c5a781ab04022d4c2f4802b028e0fd406b8b5504d2083402c402b800e04ec09b8b531f0633a45a781ab1aae02541278de1065603f46d082150966011c6d58e7d076e2d5476682250056001c5a781ab027e17a41fa805880570b8415a8db709b6089c2708cd7019a030c73982ff00f201c416c8eb71d8200ac5aa8879044a3b346ab8095065603f410a84b31cfa36ac26d84e11b6e033411380c31ce60bfc03883791d6e3b0476b8101020a3e0c01e8879044a355c04a832b01fa08542598e7d1b56136c2708db7019a089c0618e7305fe01c41bc8eb71d823b5c0808f831ebe2d640b682e3004e03a4012817f1ef605cc022803b05d500f67a3804f00760baa015cecd06f23b5c08081051ebe2d6477c811d0056010c01e403b9aae033406180ef15b60c1c01d811a808705b47a3403d9df20d5421b80ef020a3b0c1718ed7004e103c01e402d80920422015cecd1ebe3b5c016843703d60b9c0158042809f3d7c26f81eb05ce009c074802502fe3df47b38f5103260112026c0951b5636dc26d8227019a096201ec173009900ae7af8f7d1ece065a004cf490079001e5aa8b530012001c58f802b130e12aa004cb5900a6013c0048b57000e2d4c401842916aa21e421c825d02561172029cb59000e2d4c401862b0ebe0cd45a9800716aa00245ab804f10f210e412e813d03fd00ae015814a809f001c3158b1f02a9010e0138042807b3d4401e404d9ef6010e074817f004900f67a48b57007a0e740bf802501d20664173804302da3d72023ce7d04360b52022ceed01ed010e1fd82e4807b0fec7b5402d9dba3bca005c00b0591009e7d781f2804b3ebc0ba40238d6608aa00cc09f00310056011802504d9004620a8176801f04b4021400d801a0042003cb55000e09745a9400796a62d540078027002a18ac003802d130e0f32016c0b70249009e5aa800f000e1f443f7848b10c5003e315875f16b200f42188027017a04540048b5706be120c04b800716a62d5401682f5030a07ec1d182b3058a0e441f5800f0516013428586930ca900f65aa80070a2a07c2013c02716a61fbc431834a804f009c5aa8007007a0534013403d865225642b48777098a119a014c7ef009d009e01387ef16a60e1a013c329000e12e43af802904aa0c545aa80270c5615a43bb82bd00ae0e9c32a4029800e2d4c0fc803d004e2d545a98007005a12e40048b5716b23adc5aa8d57016a339c04a80fd04a600a41948faf044a3be47668045046a3e0c6d080471b5603cc12340479aae339c04a82271b6e36846d584d91b7e335c13d404596ae0c4c0df826104b6027201ec02716aa2d4c003862b080a25643af85690eee05943e4805705ee0e9c2ee865a806b00c404e402d8c561d7c58c80c703d1009e5aa8b53000e004c2b4875f097225640fc8b59016e009c3f7800916ae014c054862b005a2d4c00381f916b218ac3af806d06a900b603681be804f101414e8026800f001c17a8cd70fde33a419580eb061205bc07e82c1169e00d423e8e69076e355c05d819b059e2d4c003820900c2054c0048081008a0d0c0168eb7002a10ac0768b130986098c3158e6916aa09447d78047130e18ac2368757038a00f4283830f108e06d2023c4b3021e064400a8f830ebe355c5ab83e71d9a2d541128ef91e92368406c807b033e011c18689c1036210c40ad837b052611ca023c0751eba0fa201ac00705ea2d5431587ef0ebe011a016cb4f000e08240048b5716b20d7c241802d008a020401a402d800e0bd40164053846a0562016c62b0ebe1fbc5aa8046800f2d4c016800700a600543f780ec80a72d4c5aa803e806b2d642188034809f218c1a5402d969e11f43f78329000e2d5401680ed04be069c1b08862805b2d3c3158b59005a1d7c036402d8972001c0ac8156800f2d3c0038343005a2d540438153090d00fe3f782f2800f001c5a98b550fde0bca003c02d16262c2c5f684c3169e00245aa832908fa1fbc02f82bd1292069c18b827f00c62d543e887ef15ea2d5c20d812901fe0db410f8281088600fc185860310c60a8c1c589e713da013c029800716cd018e3af804680bf1fbc02f404790c6011c1c5402d9d6e2c647d78bed098633a41958b4f16a63be40048b5716b200b416282c31d9a1cf46d080b104a601b4037828300ca05747c1806280df36dc674832b01d6089c1648b4f098600b46d080b104a62fb45ac873d00da39a41678ecd1d6e2c647d783b716aa2d4c1128ef90012355c04a8dab01e636fc087819100de00547c1810300ea076c66b80be80df2d5c5ac816d1ebe3d245aa82251b6e) (q (ReplayFast.packedGroup 6 0x8c0718035076202140c08030806b00f401d83530262038c5a787810ad200b4166835106aa0c4401f82bd10fe044c01b81c0805b1ee456d81e310f224d43fc81af007e02e2011cb5316ae2d5401e803b01c6078c0e987b900120b341a883290fde016a004cb5715b621e43fc8307029e02ac0a8400396aa2d4c001803d01c6078c01a87ef0689000e01e80e303c600d4016803b162e02643fc81e916b2263c4c88009169e0ec4021803d01c6078c01a803b005a008c04c8b59162e07a4186898f132200245a78003126a2d5c000835304ce188400c828700fe01a421281b10a0a143c33f8603012e10fc13e83ed0081010e211832100860274099838e808700f407181e3006a00ec016802301322d6458b81e9061a263c4c88009169e000c5ab87f903da075c10281f7072a0e3c099827d050a0a1c21f8421082a01a4072402d80760ca40428351169e0f1c01640238076072c011803f06a100f601e8b548083071c417403f8262086201ec25d16a500ee5aa82ac806b114c0e94017896e005c0fe82ba80631fe40a8402785c6009a010c0210219009e03a8026805b2c5c00a842480570b74171802786f2007421b80e903d6001c012402182be0cac0b440079ef6001a00ecf83004d00361038161001900663ba84ee802f102c1ae83be801b1484344400180022d4c12e8b5480130ecc13240079f0605fa000c00116a607e400440018972001c000803116a6006400483c704160ad401680310002001c10582b516a6006400483c716aa2d64015835f002e101403b821105860b1401a801d126a1fe40064017800e000415a81e7006207440fa8203040207ec5aa80090ad200645a9887912a200ac5ac843103860a74052860307be23d40d683c5078609cc0108359067602243fc8935002d00b65ab8adb0bd200b44bc8230806b2d6408882890722025a018c001027e049c5c9803516b2000409b813b06be2d54018811d00ed00d65ab85e9020e0162018c137027604740038001056a07840f38b93024e041c5a98b55001215a400c8951053a0f7c09f802b16b210c43fc80df066a2d641af832904aa0c6c1a0833b06b209e423c81cd054a08ca016c3f501cd005e1038b550ad20d5c0ec4001803200043fc8b5310c60d2a006c3f500b60cd43d6820c800306345ac802b031e00740008b5705860882000c01916b206340c7802b003a00340048b5300020474099822107da2b6c1e3820d067e03544bd8016803300ac0038b5309722d642188b55001200b415a81e1007606540e881a1040e080c2b48031058e0d4401a81a503860f7c00c8603035a09cc5ab403196a600a45aa8009000e12e401d8569005a074410182b503c2079c0158b5316b210c400682550652118408f831506ee0444144829908aa09d41558359048a10145ab815b049a028a00cc1e30ad20fd44ac8031003100ee016800709720ad40f1802b026e04ec08e835106522d4c1fa87ef027e0cd201ac4b9080a2bbc03b8427037e0c34062402d805600d45a9802c806b0d4c0c684b9001a047a018c51b0a0e090402080d2805b1fbc1cc402b96aa0ab200cc2690946006200bc3b307b1002625c8007169e002410080170056001c004802d16a61fe422e4017828e07440c68b4f00a208041a1804b023a005c0bc80a7084500b609d8137169e08040c08343023a075c18b80a702f100ae25c8007001200345a7820100562d3c004800d031a0622015c1d1026e0622004c4b90011006613485e9027200ea004cb53000e2d3c00482010056050c00c8b55007d00665aa87d101c2200c02a400980562d543e88b53000e2d3c100801900562d4c004813f0fde05c2004c06b027604dc08e8008803307443f78055007e06341aa803102390026003813f00563e0c5a98b55044a3b346748b4f0356355c04a824f1bc20cac07e82011b42085425980471b5639f43f782e91e9200640158007169e06ac09f87ef05d23d2409d8f8316aa2d4c1128ecd19d2355c04a824f1bc20cac07e8da1042a12cc0238e7d01b60274270804305b22bd40048b5500020d540b1894d056e0522004c18b02aa00f41bc80f5005a3b5c0808009081e3be449284c916122c4419a807d10be21843b280348033075c08381bf03aa079c0f08045000e2d3c10081d7005606ac5a98b5503aa1fbc09b87d100aa0062022ce690436055423784f505b23adc138837901ea011443c8b09162201ec03e40459e923be419e84370012103c76b8ec10316136c24184811eba05f411c401983ce2d543e8821709e60af409a83e3053a14840a980670032034201ac8f116cd00b67608eb680572d640158007169e080409e814716a60fd40d5802d16ae17a4022402b96a600ac5658007169e08045aa804903a21acc22987ef08ba0d540268007169e0804024802b03a2114c3f7845106aa01540e78034809b095c5ab4049805604fc3f781708057001c5a781ab040200ac09e814707ea2d645a9802d16ae17a4022c0d716aa09a401dc20d00b100b60038b4f040204f41b8818f0852050c5a9802d0fde1172015cb5316aa08947668ce9000e2d3c0d58d57012a093c6f0832b01fa08046d082150966011c6d5803b02ce136c73e84e100860b645ac802b16ae05b47a48f831ebe0edc75b823d06f203d4171802701d200940bf8f7b03d6040476b8ec119ae) (ReplayFast.packedGroup 4 0x2d545a9822500063b340718011007600345a98085045d004677c835500663adc01a8e69169e339c7a4810f0936057c0ce8b591ebe036c16e801702da009a006cb5516a6038c0f18b4f0f0215a44a88513037216fc01c822e800f00c40118b5300063b345aa8de1007a00ec07181e30c420aec1f081d703a606fc00c84051d6e001c018803b007a038c0f181d316a6008c00181bf00320054042822e800f3be41668351000e0d0c019838d001a126c30081830882054c1cb8066801b01a40fb803b06860c8400f84050c42038c01e81ed16b20d7c23c8395045a073420a801104ea180c135844102a6019c05080cf051e003434f808a800f00046b482271b6e002c1948e6901e210141128b4f19ce126c135815f00422d647af85fb04a605b42598da1021e0d3c0ce838100ea0de421b810505c600740748025000e07ac7a487b90432083c0894011882a08ec146808b002205ea00ac93516aa10145a780150ad209ac1e389510bf601cc289835700ae1eb40dc882f0b7e00e2018c0e3007a008c5aa800303c6061425f81d3037e2d3c2418b590fa21fbc238886280472d4c5aa803d0076038c0f18b57004606340c7835300620b1c161811d07fa0ec401783a901962d3c0598521005a00fc2b483150b7e0af40dc403196aa2d5c5a9803d0076))) (q (q (ReplayFast.packedGroup 3 0x1c1a8832916a600a2005c63500ba068a003c007000a000400186350135001e071803b0006001c5ac808f163e05aa003cb5301c600245aa40058eea000e6f0803d0076038c0f180011ad22d54766800316a6089401181ed006236dc113800b000e06340c783531b42030412984b3000a003416382c3023a111c2268eb707fa07941d8802f0752032c5a78ce70a42126c0af8b591ebe036c00b816d028206740088b55169e15a418289510372135a008cef900220ca401f8e691e9201d4015401196b20c5414b829b04f2006c056400d806200046b4803d000e36840608253044e36dc0058de10966001401d83530046) (ReplayFast.packedGroup 2 0x2d6407d82fb16aa2d4c0f1847d083600b41098117007100265aa803b01c6002c5a78b5316ae00243dc82d30fde04ba005c00301c600f400380010c6a00ec006800b07620474007860303b9002e002800316aa0004005400d96aa000c5a98b5715b61ee4009833f0c6a25ec4bc81bd08d6112418140078076)) (q (ReplayFast.packedGroup 1 0x18d4002803d000e2d4c071803b00162d3c1d8811d001e180c00687ef06e60d2a006c03d000e00ec071800b169e0ec408e800901fe0b0c04e82c507fa) (ReplayFast.packedGroup 0 0x2d445a6800109722d6c25e8186800300040018635000a026c00480010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x58000000a0000080a0001002000000000000085000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x58000000a0000080a0001002000000000000085000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x58000000a0000080a0001002000000000000085000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 86, 91, 145, 156, 173, 175, 183, 205, 207, 235, 236, 238] 0x58000000a0000080a0001002000000000000085000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 72 ≠ false
    have hv : Q7.OrbitH7.ext p d 72 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
