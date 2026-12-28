import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5568)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744a81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15687c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a855)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a473869)) (.fork (leaf 0x1d22a452889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62744d893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219431825) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x122814))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432835) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1422644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1528f4)) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744d895) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1962ac45883) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x1b232463889)) (.fork (leaf 0xf21d439835) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722dc4b837) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f899) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x16228448889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3346284d)) (.fork (leaf 0x102a03) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2402803004003004)) (.fork (leaf 0x1101b9) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e25c4781f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x19e2444788b) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56831) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xf21dc39867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22e44c889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744a893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d1b3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b8e6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x19623445883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa3144a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4d893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7506a)) (.fork (leaf 0x1722d454839) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d8ea)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde1b43582b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1942a835) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644a889) (leaf 0x129822))) (.fork (.fork (leaf 0xd619431823) (leaf 0x2023fc70881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1538f6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de344678cb)) (.fork (leaf 0x14622c41803) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x14c868)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e2844f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2b9)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c71867)) (.fork (leaf 0x1171a5) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x176ee65ca)) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239471865)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10f1f5)) (.fork (leaf 0x1e62d459893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c457891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1558fa)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239452865)) (.fork (leaf 0x1c62ac51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc52895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0x13224444809) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb656a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x11e23445883) (leaf 0x120810))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1887092ac)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x115195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ea2d452835) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c234466891)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x106a0b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b839) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1e638c59873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644b889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x20220438841) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x17a2744d895) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x15a2444688b) (leaf 0x121892))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1d439835) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c71867)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1518f2)) (leaf 0x1a631c61883)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da334658c5)) (.fork (leaf 0xf21dc33837) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1d239c72869)) (.fork (leaf 0x15229c52889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023c460881)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x181efc2a8)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc29833) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1111b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3446788f)) (.fork (leaf 0x110a1f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433865) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x19623c45883) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x172ede2a0)) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1c22844f89d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1021e43a869) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x2102202402803004)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x13e2444788b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1722844c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023f470881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e6f52a6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10616f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762cc5583b) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x164ec2298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434865) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bd)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c4b837) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1776e75cc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c821) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469853)) (.fork (leaf 0x16625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2ac4582b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10d19b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x118a2f)) (.fork (leaf 0xe21b43584d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234467851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2744d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b472865)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722d452835) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e32c6388f)) (.fork (leaf 0x19224444809) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15eeb6294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc588af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1568fc)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0x10e195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2944a835) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b859)) (.fork (leaf 0x1762744d88b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x5b036)) (.fork (leaf 0x1722dc4c839) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21e434865) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c69897)) (.fork (leaf 0x1722644b889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a6ed2a4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x14227448821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x16625c49883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45588d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32829) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121812))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1d439865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2dc59897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x151872)) (leaf 0x19631c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b6354698c3)) (.fork (leaf 0x1a228448889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1021f43a86d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda19422825) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2f45d89b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c4578a9) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21dc39837) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a7) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc5a899) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1aa2744a893) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xea1541a815)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x160eba296)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be33c6388f)) (.fork (leaf 0x13623c45883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722dc59897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1822844f89d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2d459893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b839) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4d893) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x79072)) (.fork (leaf 0x1722d44c839) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c929a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22644a889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17def42a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10e1a1) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c8e8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433829) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bb)) (leaf 0x1b234464889)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1776e72a2)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e899) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469893)) (.fork (leaf 0x13625449883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1161f5)) (.fork (leaf 0x1762dc598a3) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c828))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b435865) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c457891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xee1cc33837) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x85)) (.fork (leaf 0x1822e45b899) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x184f022aa)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x15224444809) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622bc5388f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b866)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de33c6584f)) (.fork (leaf 0x13623445883) (leaf 0x120890))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x188f0a2ac)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x15a29451825) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea35462855)) (.fork (leaf 0x13e2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0x1da1b435865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e234466891)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1021e43b869) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x73066)) (.fork (leaf 0x1822e45a8a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744680d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1422644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x153876)) (leaf 0x19a31461845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x12622c41803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x19222424809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21c434867) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x19a2444688b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc53837) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x176ee62a2)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181e3)) (.fork (leaf 0x1c22844f891) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16a2cc51833) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec5983b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238460881)) (.fork (leaf 0x1722dc5a839) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15587a)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239462865)) (.fork (leaf 0x1c629c51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722d459835) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446784f)) (.fork (leaf 0x112a23) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc558a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433865) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x19626c45883) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1736df2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e821) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x1a224446889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23344684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x610a212422843084)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be35c6785f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x15e2444788b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d42a835) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e470881)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c43786d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x16629451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa2644a893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2582)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4781f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2bf)) (leaf 0x1d236464889)) (.fork (leaf 0xf21d432855) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c63897)) (.fork (leaf 0x13225c4a889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x152874)) (leaf 0x19a324628c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1822844e891) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3785f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11219b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21b43582d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1762744d893) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x87)) (.fork (leaf 0x1722dc54839) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x185703604)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da39462865)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1aa2744a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c678cb)) (.fork (leaf 0x15226444809) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc5382f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d54341867c86472d1c59543218e7e1d0c167431f84c2066c12843178d4e1c6a12ac18f04a90c2644389a6860f26bc64889ac860b2dac4a689a6860726e45b189a885f71b2c16642f997162d0456d8b9e85ef247c647892285e32f2c5988c9d16590bb65278a5103650b9e4978929036d0b960d6817104950b86188830d134e0b7e5b58bca85b712ec24042d9942e28845eb42d7897e2f0a167c9b7059d0b561b8835905a70c6418d81b085a30aa44c882cf937606da166c6a714a219f2163c72518ea1c7a162c0fd01fe06d2160cc2b0f110afe5aa8b47090d0af64a5894f03650ae65e182111826083215ac393136e26c2154c98d02a22642152c30f061606c2151c315062606c2150c467086d0a7e84890a08413082476b429b84123b5214cc2091da50a5e1048ed08527082476741e783ce379a148c1e71bc90a3e0f38de2851b079c6f0428183ce377a0f7c1ef1bb109fe0f78dd484fb07bc6e9427b83de374213cc1ef1b9d07d60fa8db484eb07d46d9427183ea36c2137c1f51b5d09a60fa8dac84cb002c6d2425b840a353a123c2051a99090e1028d4a847b08146a4423b813234a20fec1fd1a3108e60fe8d1683ff07fc685420b83fe34220f9ccfb041607cc6764231841633a209fcbbd027d08be5b58889153d08b61b4835884571c9462e87228453119c113c6a10e450896394868b0de1088e0e1857512ae15a2110c0f51781082676580011d9908064a2894717ad00a65e080f1005203da0fdc6f118a61bba0fccd211a4615fa0facda9038e36aa0f7cdcb1b9a1aba0f5cdb7181a36e20f4cde90da237aa0f3cddb039a377206ecd951b26301c6b4409f9afa03746bf400b8016363c6be8d7f01ca002c0fb82051b1e027c69f8d4f1ac2002c10280991b1e027c6c88d751aee35a46ae8d4d044234ea072cd53180a355204fcd7f1afa34c45fb8d328017088c04f82051aa207dc6a182011a5e07f468f80e503d207ac0f781f503ce002c84f909d195d002e0058cbc83cf079c66541f583f233520f7c1f519c507ae0f78cf283d307a468140e583f6344204fc20503ee02640fe81ff1aca359c6a98d551a9e34fc6a08d311a6634ac68c8d0b01ca07cc0f58ceb19da339c66d809f19b1039667d8cf519ee03941044223840a07dc04c8d791af635a410f8d611a9e3504110cd291a422fc4691421f9ad2354c5ff8d548417082c66b81bb19b1082e0f58cda841318945e042059a8a07246a341f7813208046964099840a08240fb81f303d633f467f8cf719d633b46738cdb01323362104c1ff1a1908160fe8d1a840308040ff81fb1a1d08060fe8d1c83ff34140018d0683fb344c0e18d1483f707a40fb8d0083d307bc0f48cf083df07d40f78ce083eb07e40fa8cd283f307e40fd909d213632b20fdc00b197507e60f38cc883ef07a40f98cee83d307bc0f48cde83df07d40f78cd083eb07d40fb909b213232aa0fbc00b197107d60f38cc683e707a40f58cdc83d307bc0f48cce83df07bc0f99099212e32a20f9c00b196d07be0f38cc483d707a466681eb03de42548498ca483df002c65941eb83ce33020f4c1e903d6425c84a8ca683d7002c65a41e99986079e5de8cbe80172ee465840098012314400541d78012313c00541d58012313400541d38012312c00541cf801230fc0054007801230bc0054005800a2f9c00341cd800a2f9400341c9800a2f8c0034003800a2f84003400180022f7c00141c780022f7400141c380022f6c00141bb80022f6400141b7977e2eec5e941b5977a2ee45e841b397762efc5e741b197722ef45e641ab80162edc004419f80162ed4004418b80162ec4004418980162eac0044187974a002a0c2cba1001506065cd800a82ff2e0c005417d95f2002a0bdca3d001505e651d800a82ef227c0034175913a001a0abc89b000d054e44c800682a3225c003414f912a001a0a6c893000d052e44880068293223c0034147911a001a0a2c8590005050e4298002827b1b14003413b8d82001a09bc6bf000d04d635e800682671aec00341318d6e001a097c6750005048e3398002823f19c4001411d8cde000a08cc66d0005045e2d88006822b16bc003410d8b56001a085c5a9000d041e2d38006820b169400340f38b42001a077c59f000d03b62b1800281d3158400140e38ab2000a070c553000d037e2a8800681b3153c00340d38a96001a067c549000d032e2a280068163150c00340ab8a22000a054c50d0005027e2838002813314140014097800e140c0024095800e14040024093800e13fc0024091800e13f4002408f800e13ec002408d800e13e4002408b800613c40004089800613bc0004087800613b40004085800613ac0004083800613a4000407b8006139c000407980121394005407789be002203ac46f001101ce1cc800880cb0b5400240618536002202fc297001101760a8800480b705240024059828a001202bc1430009015604c800480a7025c0024049812a0012020c091000900fe0468004807b022c002403981120012015c057000900a60298004804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x417c8308b48804b2adc55e8bd6804700c4019802f005600d40018027004600940dd80e701f603e41968bcb072e0cac1c0844a865b0cb45e144219452108225bce251c750dee73a821d1ced0cb60178035004a008c01580e701f603e40198381004e00c412a8383000606ec1bd832d08950dee01280230056039c07d80f9000606ec1bd44b58d960c5a1bdca2d06f512c643581b6895f2dac4b384ab910e128e4d88c65135503e607c8bc081f7039c01580270046009407d8bc2894303bc0db40fb945e03ec29f849505e610b224fcaed08590d161d28344892b2224574834c89232f241d8845d08e1123e2118bd4871f2a8c6478aa68247048c1c7447d8da611d6342867c884320e4210442d885a2f22239c6170c4a182a216c42d188610c2201cbc908b6100a114c465045111c62168bc888df41240e9904a84ab200c40a825508d3309c126437b86f6165423440fb97820a1407d432d865a2f22234c37b15d222245b582ed067e2aa435386a1078626c41a4c1050691119e141833c883f406480d8ac3158a06da08cc88916d604621e4c0fb17810e664018398878b06dc435899483e3288c18340e7978607c40738031006600d40018027004a06ec1e28397004a008c01580e701ea14fc0138033006206ec001802f006a07c41e28bc9065a2b7421783ab15b62b44040838107922f2c04084090c96193420f84670102188c1bd446788ce0f1a1e4c40b17ea0a2451683c888970f4c2bc8573066621ac22581b703661ca436586ee88970f4c2bc844a81eb2f045fa80f488cf28d45eb8a2717960d5c4ae8b3908c72cb46428b32878b0f14040840b17ea2f0429f8a2d05120f22225c573066621ac0d9867f036d0f161c0844a866b0d6c61d835683e300940118027005e00d401580e7066a0e041e281f117850e5e1cb8bc8810302042cd8bc0870b3d847bb41f197ea07c45e083850499117e7eb81cf1fb110ce8358432878b00940118027005e00d401580e7066a0e041e28bc117ea2f0a229cc3d090d113e1d284828897200c1e9833310d615e42b981b3036e1b4c09a443f92c225ac1ab43d187a241d2219c3d120e510ae5578aad17ad10a62dd860a864b1b2c353832488432e445d3441f96ca2d745eb441b873e0de220cc82b10760cf45e14417891230942404405880a18fa0a9c15302ea236a205c24f1846092a204c8030b72182a203c1470292236a202cc590c81100e1ce842c826b1bb409a86ea87ef2a846518aa487af04341fb81b681d72dac1eb40e781ce03ac2cd8a33004e0094201883b0a7e0f22201ca3301d6166c1e3824f1846092a200c5b50ad10d3e09e813b0dd10ce650a89ff06b10cae50683c507320e0a08cc3c3134d039e0188033006a009c012800317820204073832b02322f245e58a0d0672066c125433997960e5c40186cd06fe1bb409a8a2f07a60d3c19c43f7869e055c46d43d590fa26ba19ccbcb11120e9419c437d8e9e19f219dc49d090904661958bc101ce02045e48bcb02320ec41bc8bc2823300945068027072e0df4018802f006a06ec08c833b17850df619e8bc286f32f2c25d834486732f2c4d789a9063a0b5c2408c2509110cae0188027004a00d45e0808101ce00cc0dd832b179228341fb824b1846093a195cbc9178202040738027004a10045178031006600bc01a8027000606ec40186cd06720df4196837f0dda04d450686090c0e1fa41bc834b073a10b41ea832a8803092c611824e87ff2dac1838327021a06da1fbca2f06f60cb41e9800310061b341bf86ed026a0d3c1a5887d036e15e21a7c10d069d0fce394867f0de50ede36688190e561c8a1bdc37d11122dac1bd83b687d71cac3978bd687d3406420a901a87cf2bc421643e5924a317449143d79112269a1eac8f111fa237a1e9c8dd1926236a1e8d06f03aa41c21e7c8a912da217c42e43c987922f021e3cbc10a7e0f1a1e6c76b0ed206ca1e1c96907850f2e4968ad111bd0f2631c8c690c750f1e5e0882b0b7218e21e2c8030b7218221a8c5c10c11046651788030c120e3408c433d834e092a08cc33d02321b342df83510dd90e3e08c86ea866b0e041c7880306690f0e4b381b2867328bc0dd800d06720ede3538b6b111206cc4b389a686a31bf437d835103650e6640a819b04990e5e56e83a5085d0e56495892d17ad0e3e1278221070b20541c1c60918d2181a1c0ca1513fe0d6a12ac81504a90dfe3758c790dd10df6574888916d60cfc1bdc969134d0de608a82e7036e054446d437796be2d9c5eb43519146220c48d432d95ba0cb4623842e868b2f2c0ca8344869f05440db434b935e326c4d4434982ee06da19dc02f006a00c401280230056200c19a838d072606ec1a5833b1006283430486070b7e2ba419f8bcb11121b343768729066e0d3c45181b3023e2a7c0ca8b7906910d3e5e58889124a0b9c08a830713520c745bc819509010d3648e8c9312350d2e01886cd100600d4375833b95ba0cea197c803065d0cb656e832c86932f2c19b83458932121a19fc2ed045d0cf637586f70dd10cee574802717920cdc217408181022f0a19cc9690b7e1dac2b44337874a0eac1178bca866b0cbc110835b0b722854304433391460cc643188dc865f27fc2e38608865b0e74219432b88ba117c38d43298a461cb43794327934e052c4d64325838e)) (q (ReplayFast.packedGroup 6 0xa06706827983d237e2134cd99041507a628781e9050209e46dd8d9704d107a60f48dec8a1f360424dcd571ad507e667381f8853f33940fc425b853e096c287908684b7096c847429f853e126c28790848937096c846446f88de411c24d903c88df11bc828452d8a5a411424d903a8a5b11bc82745098a12410c24d90388a1311bc826429b853614447ea429b88be3f8a14cc2990a223f4a14cc45f1fc10a5e14b85111f9d0a5e22f8fdc851f0a3c14b850d1de90a5e28a8f02851f3c14787428d851a0a3c2868ef2851f1454780428d9e0a3c3213ec27d051a1434778428d8a2a3bfa13ecf051e1509ee13d827d0a1a3bba13ec5151df909ee7828f088413082413d85311d7509ee2948ec884df0a6c13785311d7109be2948ec6847b0a6411e85311d6d08f62948ec484730a5c11c85311d6908e62948ec2846308c414780a51b8209f2118c1e91be1082e105828d04f609bc6de420b83d237ba0fcc23d0a1207e411c820b046214b227fd03f15d6410225ec9b9136a12f416744bf897e1392264c4c9178513560e1807f09a913f60e1856f0ad1137e39484fc89a3070c03380628727137c1c984d089bf276c1ae44dd8e5a13fa04ec1c3013a01fc0314127842e049c26f84dc834702ec0d1828502e2095a27cc1bb09f111d60e38474839f073c4e88a42884316fc0194009801210821e7c001079d0ff60e18400866f0e7419b420797860fe41fe8206859b071c16642fb838e0bea111c5d70ea2088a271c46100120e2c27144d78c1631843084487849a3064128444986de075c22484d6864b121c5e540f581ea03e20e4ca510649026e0e4809a8b43121c5e5448189022f2a244c4891795001e00388488b3f000442e41d583aa2e222cec0051141166e0eb84d68b3307242d9413f8d5e04fa153c001054d155e00185568237071c08d439b839e0e6a2cbc1cd0d91164e0e180628b2306ec016442f885e2f22218c431179116360e3867c841b08345e1429d800e0a72107c20f178510de21b8bc88b13075c5cf4585965a2f2a2c1cb31179516060048ba68adb2ca45e5456796662f2a2b2cb2f1795158e5958bca81e303c45e0448389062f2a2b0c63f178115260e1856884e3190c5e042438c722f020ffc6411781039600484e2814b09c40528d9d01ba364c6ca8d9f0c9e2f046bf8d831ada07fc6a980bd1aa902962a482431afe35f407282431afa152405281ff1ade355c11e850903f208e4105852d046233945f48ce681cb35a46b680e503fd02966a980a51aa9157e0c7855d850a095a2adc0b9016a06c21bac37513f20d6a2acc8890609102629284088aab2e5c1ab45539c3e1cc47104551875206c22a7c00909c503de07b8bc08a2706ec453853d0a25089e394822682630b1c098872d036d15364e889d717ad10d621a8bc88a5b14b467c42438486361a013c02720c9152e01390628a93090c6c441f983f23492284c5091a69140e05f81990a05151e0ee8c0f03c10bf679c82fd1e75140e0e1830f0a0515167c789bd1f21150e03f8a23178114c675881af1d5d13ee7428e691cc1105e79c89311e750b6e1ab8bfd06bd0a26169848a84cb0b9c27d81b6848f02ec12b423b857612a41ed421f937226d45eb4205929a25440fbc2db179507d61b1838706bd07be0b0825f04a507ae28e88dc835f0a245e141ad835e06b40d841e7882e2f2a06dc1610499027e096844a813306ec289400b83d614c40f381ef03fa37240fa82470476002c04c81f7040a36946c98da71aa6087c04f8d551b2a1784691409f9a52350404f8d551aa636546c98d311a66036c30a8bc0813f353c69d8d4d1ac635d404f8d8a847708ec6ae826501ba35c2123c26501ba091c6ba8d8d0016369a298c1e91be907ae7048e070a6207ac6fb453183fa371413f829104eb07a46f941fd84ea14c41218d8d03fa091c6bb45319b46090c6c38d7d1afe36846ca8c091b25090e0fe8d731ae2087c0ffc1f31ab107f60f9823b1abd07ce12185310a8607f40ff852d03e5150e0fc8d268a63142469b452d99ea150467b45299d7a001c75f45159dee001477c45118a222f047e483931f9514467e48a331f95126e81a8447206d009e01390610936417a013c0271795143e84081d72105096e84480092115091e11d8d6304b614240fb8d3e8477091c28781f90475143e2848d3a8a1b3ba44458eea8a17081c5e145099a62020469945079b263654282c6630cba06da281c06b00c514060e481b489ff147c37944fd8d421c8227dc86b11c9107680c841d203513e62db85190a2513de3578081040d13d65e084cd09e716d42db81b289e3262c64c899282631c6c098871e89df2f2c5948c99166108461088bc289db2f2422d8436890b12145e544cd978218f426684eb8c9206da274c0bb071a0d6a273c0bb06b5139644489b089c32f24226815d085d137e5f981de89bb085c09381e089b7068c0b882850495136609c820689ab064c03144118822104c0da44d3877e0ef40d844d194662f02267c9911916264a266cbc10c7a03cc31c44cb93620d244d344c9840e083402c84c7843206d2261d019156a406a25ec73917ad112e0ed8bef03bd111e2238bc8865b10bc5e440fb875610ba073cbc308fe11e410340358cca199c5eb40338ae61822018c7450e862f5a017c8a9036500ae35381b2804f) (q (ReplayFast.packedGroup 6 0x5940b481b08ee305c40b981b08edb0dec74147679782024429984cc8eaf137428f872d0ead1d963e587c9036d1d8e0db862f10fe2a923b0c8850d8d1d7e4c78c8713211c2e5a1870a8ebb2f0405180f68eb71bcc3abcc710dd91d3e29f8ae91235121e13084868e9b36543278d928e97354c2de8d548e93203c3754747850a02841284745885e311c218473f943e27d217ec2fd1e5a3c4478c45b59146229c0d9418d945e287c19a400b853e16d43a28e0b031a1cfc00547458462002a0c6c18d1bed149e5e48fe507563f9a14fcdb7025a36e20fcc1f90a4e0a7a3a1cfbb142a3ee239fc1fd01491cf60b0873b88b610e22e7c5cf0a7218e2023c0470046164239cc5cf0a7202620a6c14d154d1cde1b68360828f05440a389b0806f00dc2c847358c9619345eb473390ea15f44c6472798c22652022c023008a1642392c88915551c760b5828b08151c6e56b869306fd1c6615982c88e2f237c0a788dc85930b2415340d981c2036430347158e521a8438e414d829a2a7a388c48d09151c3e5e481610e1b1114217426585ce0992385ca450b091c265b586f88e0f12ec245406380fe018a112c7290d16089462b86f28e0b07940ee470388762f52358c2830d611c0639481b68d57269c35589b1020a06da37fc1c70365082e80985ff0d2e07ce810902307d2401c80640dd83e6037410546fd9e323cb20c6ce1f031a3882206c40d07c51be616784a3060e22042c781b68def16540d946f58d422a9c09e87228dcb26ec2c789ac8dbf3fec80646dd84ea0a4236dc4990915045e08280ef1321042e08b810b13211b2609583e0821b2654086898c8d8f218c2cf4197832e06640d846c5923e323449046c38d0606ca207ced910ea3b6a206c40f08191b064d88105134d1afe135825d17a91af633f858c84cb06dc132886b18ae238a35dc58d03651ae60db82cf10fa26ca35bcf871f391ad61c68bc08d670a2c358c16b04951ab622d843685970b2c15346ab90fa26c40ab8924867b0a1419e46a985ce06dc43e89248d4b0db41ac46a398de1bb234fd01120411a661c682da8d2f14b428883d10b5a09d42198290881b10345ea4695850a2f02347c6cb0d9e06ca316c62d17911a262ba85488ccf2f2422e86668d0f14fc24a4685800206ca33ec2cf036e21f44d8467b8496305412845178a2e02621e2c2d1059e15ec1e24679859e06dc43589928cef2f240b086759792111419645619782191c2c785608ce72f2c0cd849d090519c64398b53131919be2ca85488cdb115421c466b941a1494334c57d101e1822333cbc902d611c2332c455087610da32ec25d04ee0942328c8030ca119665e080bb050a03c232bcaeb086119560d986410131194e3ff86518d9a1fea321c51b0131190636c86d7036518fe0ae81b08c7b0a0c12b463b8daa1b4c0d946398a3a0262276c57516a613b223ac6d308e913b643984ec8c6f15e4323860c8c6b06dc173887f124918ce5238a49036518c6221862c8c5f2ac455981b68b0f161c27e462d885e306c21b4551874e1542315c12b08a20aec11d8c4107b118a615782a687770acc15343b987760ee40d84623892e122a30ac44301f518162e485488c07220c2cf44ed93f2263217cc44317920e7427641d793fa075c40882f88c033fdc80542979fd63efc14b45b39f2a3ea22d5cf6b1f0916a67b58f7e8b4f3cfc7aa45a584723ca22d1cf151e5114a678a8f2e8a2b14a428a456f9cf63a3a2b4ce7b1d2907a60f48e648a63393c732450f9c9e39aa0d2c1a51c7514366fd8e1480d301a470744c59bf6383a149c27b0b563d0213dc2390a623caa11cc4c5047209ec1498ee0898b143478b4239893608e42d48ea689370a042d38e90850309e42d28e7c84f307a42d18e6683d307a42b78e5083d306942b48e3c834b029c1408e26814f01a413c8e1080d309a40f48dfc805b06ec027802c80c7070c0538069034a018a1bec6d71492071c353868906f910064b4857103861d642ca840088fb071c526876908f911be5cc87d0828313140a041f383e616ca105c1f31b06082c2878d9a84d307cc134849b1b09009e23780268b5f11bc2d7452d8a5a16ba2ffd017204d17f680a90268bf7405c81245f9a02a40922fbcff3200917d67f990028be73ed414d45f19f163e8a2f7cf8d1f4117b67c58fa08bd73d847bc45e99e6a3d2a2f3cf371e95179679b8f4c8bc70a3c79042099d3608222f0ce9d0411177e7388e868bbb39cc74445db9c8e396a005c00b1c6516d60058e308b67360c13441f38b6607cc6ad45b39aae35ba12dd07904b50a4683b825a84ff41e483e4275a0ee41f2052c0a51c3108c60528e16801702940058e1c83fb08c46ff40a58b6609d4148827f014a07f46e345b3846238122d8c2311c01096e83d825a87a341b41e84027a0ba009a2d7d05b004d152e82c854a8b5b415c2a5446fa06611ba296d03108dd1446816852c8a1340ac284429b9f8e0a6a14ccfc50531117e7e1845f0a223f4222fc45f1fbd16ae79385318a1a3c4a147cee7051d0a36772828c84fb3b8c13e45159dbe09ea286c2930a62145476e850d1dd9145628a8efa8a633c1478342099d5a0822137ceab04dd08f6754823c8a533a9411c42938b520a4c2948ea30a623aca294c5291d8116a674685a79cf2169673185a39c9a15be71c85699c46) (ReplayFast.packedGroup 6 0x3244553489982ce05b41694897870e0d9c1ad489582c60574169489384be066c06d48918b8a190a447c23d1cfe3a4a43dc87b0ad922362be887c847b117c11e423988be08e2137c45f04dd178622f85e08413117c104427b88be09ea2d2c45f0b490a4e22f829290fb2d1c4c6487b9902159a2ffc5bb13fe27d2105d007081e404410585ff1ff6149c7fa84c3204121e6141824a809b02e4026859090ef2834292860890df2f2c5a3894d0b091196232842c86472f2c4aa8322832f04ac12f819700d60762436cbcb172e25842b648678252104c1f04861895207621d5c3ab17911ece29b87b290bf2f242268161085d21761bd8e7e90b722bc29e891a90b32a7c64f8aa090af005c00882d290ab26ec07789ac8c03407480f84c31fea18023becb430ef9214e37986f198ae1bc2428c091012a19e233ec6e50cf9213e3fe880517ad213629b872d0e3d212e10a809e909300140db4779972e1d4c3bc4847842e077a422c1df03b620542bf860890871b4419642438b2a090a420c815035e094a41fc2d10af2202241ec79505a1202e4db880a842b086c10a8bd48fcb01f41e444fd8b1613f23aac7550eb206ca31bc7e518a618da32dc86b139e264a0e7c65b039d031e5e0838d009e1644063822088bf3a8440a8e9e814b117c052883b1c2502960528e2c9077387c7108c1f1c1520de80c8783203520d62e186428d4b0c343524833956618bc2bc82d09063097c05d81610abd20be06f81b690532bac2384827815e0cd2030c1d900c2076a412c191076a05a2411caeb08b62a9a40fc36106e60d9c5ea45179156145a356c3b10d590d161a28bca903b17242e681b288d3269c64b89a8813728bc516835701762f02020c1b5098e01bc01cc041009200e404d41ad835a0eb408d424f88d2093a40dc38d066918f60c7863c902f16e43fd430992ce0c22408c7290d1a1bc2405c87109fd202616781b7110226c23f7c261015e09323f6c36906bd1f962bc86470c1d07860ef8bf303c11f8e05d871c8fbb146430845f7849a300412945dd8bba39b473045f593f225544fa41078c16041c30444b584c2066c12b445995d212d20ffc0e1019e07fa14dc29b08b109f614d85f4847b08f413e4231846238b222fc0a51c5d116622c85f6881f1164800428f88be3e547d7428d851a103c1478f228fb70a3478f44c1851a3c7222fc45f09810a667d982988f6f02fc3db45bd817a16f45e045d5817a17545e045d3817a174c5e0478784c202bc0b5863c8e330c2c38c476792aa1e1a1e7ca4f11020f3a2e7c6cf0b9d1d8604787668ea3228c3b046318ea215d430245cb8c622f2227cc53909f114764b185ca8a2714742894783884e1e0a17cc2f91791143614f850c8faf2f0403e80f68f631ec45e147d38d5e08443e8c28517851f365b585668f972d1c2b243b387660ed40d847c988aa11843dc4787972e1e1a3e3cb4317951c2e5e5894d16d61c2a178cb6b05e11f165e487c3888610ba3e0c3b305911efe7d88298877303041dc47bd857a06cc0a189b08f77253c2ca83068f73098c12c8bd48f6f03040d847b5929a2f2a0a6c14d036d0ff62b983fc8f671cb439047b1850a0ae23d7c69b0d790ebe0d38706875b0eb41d781b08f5b0e341b047ab97820a1405d838d01ed1ea605980b7036103e65e080f717d603e228ac5150be90f265e080f717da0f2201cc039007e077202acf9900a713047d6845e8093012402a81dc8083010402981dc8f4f1834629860e8e031cb438047a59b2a364c084874d178116ce79c8c391e750a5e2d98296805f22ac01747a393f627d20afcbc1050a03da0adc15b02be06c23a4c5250e91131e10b84c689170c3424e848a890f02bc24347a192be258c0d9470388821c0a202c40517811e7e40787988f3b14f43cdc6cf0a320262289c6cf0a251e664ff85250c1513e636784f8891f406480d841d091d1d9673a87651ced1dee176877a8f0710940da8ac30f051e5e22c8ffe8f2b15e40db4793810226aa3c8ca1f134d1e3e575845b16d62aa23c6caa918ea2a8a3c5c04b01e9045e08b84fc8f1320042be86088f0f1d4c5a38b348f07000c0db4781910e167a3bfcae9045d139650f84e4865f1494197477d948a1dee5b58b34807b088401e80f08cdf105c7a145cb8b9619ba336c43b0cd913ae32384ea80b7076402d81dc820704040818bd48ef320ac329474395b210c2227cbcb092e113a1ecc2b707b11c9e24c87068d2f0a9435245f38b9a1b5429d86388b632d1c39944ff8e4e263a105c4ff0415149e27f86968a2b1d0c2f942978a4e1d0c14b450989fe142222fc74308bd0a7e14f85b08473103c28a41f9853e103c0fc82391e5d09f6207827c85030a7c0fc82811d290a36207828c8bc7103c2f14231853e08c20fec29f03f9029614f80a484f70a7c20781f904f516960fc829f081e16920f4c29f03f207a213cc29f03f209e2149c1f9053e103c1498f5480d307e414f806889370a7c0fc849a8eeb07e414f82811d1d069614f81f90349029e14f81f9014d09a614f81f904d1037614f81f901b9176e00585da8a5b13fc296402789fe009a2d7c4ff0b5d144627f85108bef149c2fb45f58a4e17d214cc74305310a6e3a18fb7053513062938fee88b3149c7f842958b7e170c0d940e5898211641c8829501c905a609c811a82cb)))) (q (q (ReplayFast.packedGroup 6 0x24c046883c818f1a442cb40ad815a031a0cbc017002606b200ac015001a065a2dbc8a70b6e190a32dc19b0fdd1786502865a851b1784146420984120a322f1c5e10bc50f4610485e284ff0f4413f427587a209d22f5c91f0bd524c648f8f74924f247c7b942318462249a052c0a5124d09be74c826e924738ac49148bf866a22fa0bac175179124562e989148fa31d4c3e8459f948e167a301c94b0c0521462ea89308d6b171c35a444d889a2f223bcc09710a11ab63568bc88ba317443bc489188ca2f223c3c18f0f0d1ebe4558890839f281c0e747198d961eba1d0c3a10e3117ce45385f28417082c5e1478b93f21cfa3aecbc102061d7207fcbc101fe1e2a04ec06701392756186836d06b1141630388510a092646025810f04410b0e24c8482854f0b0c15344d580d613523bac2cf097d014e82a805284731dd411c450b93224062107cabb203500fe285803f041d16065b9858090bb39fc2b4420b9cc22172029cf891f3a1efc14d820b00a63e647bd8f828a030b3c3178501036d23fe5e0809111fd0a06186822c847b0a0411e49d1834e0a1412349cd859e22044d949cb800227262e085c50365271e12f819b04a527160c7867a84e32f042758271099924b641c892c938726ec4c94977896e143a2d6c09312ed142628885090b5915be0d3867a8a9716542024501910221c42ce446d9b2a043c6c94433804e14241e8854b04fe10cc12d4427895a125c4c641138516095a088cd930222044a212c56f0471056e80c901b083e109c21285008283056c126413f88da050409f49c1812e024404a8762937f103c808456f931615ba494cab90e69034e06986088f072b143c1466f8cde24a24decf2d134126be5e1837b1cfd26a674b826e934b38a449149a3842a07724d0cf431251267e7b78f829323261c80d498f896e39524c5c4b70a611bd67a189291edd1a7e749823c8227044c5ea43ad875a1b6a24dc49b0471053637a814c88bf17e43cb869f08bd24ee12f819b1275261e21284270369157e05082610abd145e2978516930b2d445a68bd6930706cc318c5950c61168e2c381b28b370dcc2cd41f98b4607e24bec8630f0125de04682cf0b1e07c24b9c9bb0ebd25c619a875e91932f2c18688c880bf092c02f824c8b0320b42c047d1833a1f44125496f80fa06d22b3cb5d0acd046e092811a92db0a1405d824a92d3147c32484d68cfb28b433e4965844e06dc299813092bb2204251495381761aca4a3c4eb09ad05260a4859c928b0204344494381760cf24a0c72d0a3e1bb2498c5c70b760cf45e0460d9c1624c2069c0d30c1924fe1c4836506b524f650a89fb06b124ee145824684230854108493180d224c249cc2cf0af2133a49bc537120524562dc85c7122924d613b82568c0721a430146718afa19c2499c59508d116b6013854b0b591df64a6877c9263154c25b492d94621602495c11b03c6077a2cfc869110a167a481c80b10790486090882491ff13ac3b0853304e331941384711944627d2065c0cb01be1c7a021c4b30e21008e01180428b4b16940fc48fb8196181a36ec5c50a36182204dca1f0135190e29d86428c032b0c0db45ad87a210cc36e429d8c9e0a722d3d007201a1802293c5ad086512365e5848d09661682105c9030415117e481852683f323fc2d340bd91f602f422f81f8850302f447d82808bd723fc2f5438591fe0e122d2c0bd11f616920f4c0bd11f607a213cc0bd11f609e2034c0bd00d1126e05e88fb09351dd605e88fb0ee9069605e88fb0349037605e80dc896f23ec25b45db91f6176a005c8fb0016391c72e43d192060f42219c903086524a647f8f58924f23ec721492391f638fa48fc8ff1eb919c650686709233036448e414f81b20b3c0db814f132516464448aa88087010c2c84489979612246148482922b2f041c6835692270d64601835e91370e3405d835680771a84559889a805b0b4c01d80b900592446095849907b50a4e2ad835684f723ec47f80bd04f6169c2d98292921f0dec72f45698ad208f2485c523036d22e643988b8920b2f2c4aa87ca8b6716cc7924903a0ce2de483448ff9e9e25447a844fb9cde13ea308c60d18aa184235ac5d30b721ad419a48fd90d6232a47dce35033a38da3b6cbc31cc239b43b648f99796125c186848290870eac421444f97960c3422748c59796231424043df87c6303c1ef48f7898e151a47ac513079923ce3cb901091e322b445781b291c70254048862f1586110c47148ef850a1ea4128463f82c618fa475c56f047123a609781b28f3b1714457879c82eb15443b8842e829305240ba878c91c7125c15d83a507c519ee14280bb0cf51b261d284990d9105de0a581770f192386440878d02ee128a46dc38d01460d6a46cc4470861235e5e483a50b951e860d987a10b3d235618e835691a727fc50a835e814f02f45e08d7d0e9a029a3a5c4c7042109a613480bd9aa635543a580bd1781217672a8e6910b9233e29f8a2d124d23362608f30919728342be898a9193125c1d2844f18521222150c44705411b2622286c8918b311424248c18252076a134c26901ba1d346bf48bf86b60d5c507896b132922f65e483a50ced22e64fc89948b9f22ac2e748b39792110c1d28436889b05842268430914305ac31e489f835e1f84205489d916622dc304489b954a) (q (ReplayFast.packedGroup 6 0x101232ac1b30a721952078c5410a7e1a54078432f81020cba30cc6c10c3108c61188e1f014a07f46fb8c1d1c4103561b380d4880f22d443588b7080d11d6369847492b328245e54233984e08ca1a0c08306812236506888c8e4f063c4ed413f95d604fa2ebc94f0bad1bc60ca8726807b00f45e0420b87622a9a0b3c1670de106960d2820a8d77023c35d4835811228ea151c3a5179106860d082a28f03291c3c0478b94b22f2213fc5b904fd1b664a4878a8b371b6441a45838b362f222c0cae70b0106b604a81ac8903252c4be4197801e065a229cbcb08a612022b1cbcb0b06326c2b1446388c62f2a166c6d7059907ae56d81ea8327256451b409d83260272318c94f0c610e4e50a83928f9b1f345e541838d5e060c390456b8c5e06dc440878c88a304ac22845498ad61522228c451047518664d388e10b2a186430b8ac6959b110c21b444984c61122565c80315312b261198252958f1a3c38082c6957b1a342cb473595c22b9c39a492b9792110c0ba4233846608fc4954147828e06da55dc68d03f52ade3b88470956b1a9c39045658aca2f2a557cb6b13611a6e1d387c48d032054401825086771a6c340833a807b0e3401e4aa78976122a3a4c6830e911cf61ce873c8c171494409860a954b065410a81de953b200c366875695331b34408474b8e962f0a54ac753168a1612548cbc908860e9431642b9943e2dac44489610d81055e04082b88297052c0ab891c824f063c12f8126950f111c2174a858da210ba432c13d027607ea3c0c8650f012a0e57588b29503173c53fc1c90365233e57488ce90b32ba442c42cd8ed20b3253ec2cf1361082e105869e865f287c07540718afe01c41974a7b820e1c0253bc4df059d0bfe17f821494cb2064416821e94332bac22d86a7153d0d06353833a80df22942fa404980de01241a0455b8b7a0d5a1aeca2f14460d7201ecbc10362156c027803c841709a414f8e13134a082a4fbc6cd044926ce1b68a0292af2f2c24c839f0905243e50689f6820b03bc082875e88af115c21846038b6a180a11cce6104711d1e516858f13651bc602681b08ccf2834210459397920e7433341f99e2207e22a4c58b0a9115a61f586cd0ad2213c37845698d9a0fac53244ed92ae13b2151c00d054601ac2c9450f97962dac43644b794322f220dcc1cb037217da13cc261031e1d1a11ec269053e384c4d284c5096e143c7258279047a243c2b4473d888a1cf253aca2f071a1582539c7710abd29c650685250c0d104e094841307b91e2e452878a94b305ac2184a3d805e17fa375c57310ed00e651e803884ff20ac3284273888209cc13f4145941a1494375886302891bae2df88030c760a5408f86ea828b051446e471197960bb452c454f92921c42253c38b0972153a149c2d305251126253844894df13ac3d34a6d870a17b24faca1f11e227d2259cbc3032a12cc10d820c900b0dc41698a028603131c180821483d720140f54869948e21a2203c7010dd90d2e203834a94d71cb43774a6982d62242533cb470789299642786f28e2f21dc29287990af204d43768717105d00c64dc803094c7111c21b4a61826a2576167895d036d251e2dc8803026a200c4a3432397961d4c5cb832294bf2f2c3a98b470ac900e62638039036929665b584ee94af283429283d2902f200c40b4a558896076c2bf887694a705ac21c47cb93061bb20f5ca0b03d500c64da82cf0a4600c2136cbcb0ea61f2a0f5cb8d167e16220eec8ab03d503365ea821504da077202dc0cd00b5292e2be832e9307111c21b4643878a0b3c321416d857a260a0b3c16d02cd11d62c68475025a0f823a0c741043d13468148510806300c4376406d8342134201cc06d0071290e2ca89a694770bb43c040a1814228ea02ec129089601741f047e5978203f43f24a4195b210da51ec21714791af634e86bc841f083c80c4293871a0a4a0b3c167036128fe51786f8947b04a42254a3b82d60a2c25a4a39874a10da51bca4f0ea115962b28ca30ac528d673f826e93af13044eb4a338a421924305451b8b86146a514c269145124165e58b971209232e64b88ca94633d1c2f54a298a1a2692473c87311cd28961d2867494330e943e241f99e4a105c0fc4a1786ce0e241ae4a138932066c241488d911a20f247fc8ff036d11ae152846a911b21ac27f459b874e10ba252ca0d111909fe252859a84b709fc12d49ad935a32344d546bb85ce1aea508c4ad168e1222504c4990911122e0ca848a822304446ca4687945a1a1a3a7c889145a1d3a41ac53d106925ce2bd8972940f023c47f42999f320a62501c0a30f5924863ed8f308d7714dc49046a985ce1aa429b86c48677190435d42d796d60b5c19d4a0191520f324e1c579138527f628380bc806b365401a8d9293ef15e44dd89968243057409049c782c2224c60089c690d321a43c049db84be276a2c8c4ad1686120a148cb6b0b2109d613a829093cf1a8455049dd910221624edc7a90ab9044e3d48112934715cc4c640d586e603544d1451b941a146c3c449d981ba13124ebcf31135f3d1c493493b861a11ae1b4891283ef0b4c0fb433b861a0cea0aac155127504fe09f846a923f3c44348450f9c96394c28789ae8fdf3e247ce46918a52105c4d04433a03a10ca2ebc5d70f15190e631899280fb008403e84c8835b) (ReplayFast.packedGroup 6 0x1ad421f835b122a11ec23c847710ae11fc18d80f90a82012c028804f0526059c0b781c703660bb40928b43110e28545e48863138605340d7803f000a26dc3c984c8807f2f240db87011282111c1508a87086e0f840c1878f007e1e0a0a6c2c703161dc40cb872d15d6116c357814c82cf170c2df85b91782171c48a885701f2013c14981c7036601442a085d3071a0d6c50a86b5087e06b443184ff136e1c0416387df0fce1dea07ccb6b004a16fc2e186b5179231ac2e385b917820e3408285d3087e0d6c48a847b10ae0c6c5e180f502ce03e20b7cbc9112a28920b3c2ed1112064c50c81b281f32f2450a80f9086e28e4223894114ae149443587950a0904165e485bf0b860bb46358b6b074a245423b8857063604143508ab3104603e45208a98820b0414562813b059a06cc0b3844502560f820b3c8870d42219422382a10d5a2a7a082c3a50d420bb441180f9020a1a844118a62820b149409a40f9888a18fc21c40c990aa264a043c819031100960128193052901b61b8835a809b2aa4099822e804b29443b481c7179201b45b585d3009a0094043894d15ea29a40828a2f145a0b6c1ad8bc110ae226450a837102ce14ac064839701f20f4c0408979135904165e4802514a21da40268af5167e04144a68889155e04f44ba8979059e0e945488151869a18b4058844707a504f61d28aeb15be2b9457c862d086a087c2238b20810f00945e483a516d6258415c84e513e2278c0828a91010d033e06786aa820b29443b483a50d3a04140b78af9092208ba082ca510d79021e173862d088e213c46f8151121500965b58a510ed201345918bc90116021c1d285d3163e2ba432083410d4e2f04096822f0e4a105453c813b07ba21d41db87b3004a1a944d9818d057206aa012c889129a07ac16784cb135628bc5158a1b06ea00942508992809b2f24528888916d6174c5818b8d17262e5c3f987e70fb22c743528105163a2e5c5c98b8d14a21da40e383a50c5a111422386bd0062128c55789ab178228bc04080f90aaa0d6c06482d311320132082cae90d4e0c5c39287230a6e04f40be84cb097a28bc4d5835b142a0412594cae9109a2c9e11381b6964712b457a405b858a031402d4b218ffa00c2036cb2106360b6c51785d30ab202040364b21929a2dac2e985e701020c6c0364b1f98da172440e864112f92c5e223852507a52ade0c981b292370a1c12b44ab929612aa41ac08b078620d2472c7010d9a1ffc11281b70a460ca4376812d088e0f6a21ac44502b210d2427c44708862392067c0cf123506ae45286a8820f1494083419f8baa171c125400d80260034152822c83172adc5e441898356067c0c581890e56213c0034a9596d62a5231ac4ad092e118a17bc2e705ee2ba429b8634920b154433a454b8a962f023c4c5c70f110c8e5e583231946241240bc7691056205a229cb7916d6114a055c38d01760c341b040a9815602a41634b15863a2534241495997922f2c1d28958856f0adc0da4b13955a087a26ccbc309761362587c5330aad191629f86448c0b1dac3024b099c16154c5844b0d8eda26a253dca7b0dd9050612f8140961726ec3a3485b942a0d62306c54105ea0d32010c01900420102298c60d0a611d6e28c875a8f232224574885a8bcf22243c845e58bca179c2d98f30919f22244674885944e2214478891a898b09a42624645945a19123d1c9490f452c2670989a48677020c043808b0ed20cea57fc3ab07621e3257dc89b06320a4a57ccaeb13292bde4b5896111352bd65b5894d16692bce4188bc2885313ac214428784ee0a1c5ea444d95d6113223ac3a5082a110c23a4af18d060dfa4decf25082e26f2551ce4b06f6126a2bbc4eb0aed0fc61d58aeb07e22aa21fac3ab0d5e0fd455143f795661a841fb473991561ce22b6c56d179515de4008576819f033c4924a439792116c23846e98a4a1ba24b1c96314850aae5e584bb08a507de0fb8bca854f0aac1534aed97961da42874add8756143a423c82b140d092605f8249018215445e441298252211a56cc12d10c12b4e4f386a110b20f8a198ca0d06612b1e25684990ac915de2bb86108e77110c39d49518da61d224a3c2ed0ad90ab615682a68e8325344a882c286430c843a04249815e092405d8bc1179210bc543870f0886200c2928667141a295c199886b0c76251a3e1c7c317912ad641583eb0e4505a6092816893a706cc2da859a932b1b44238426b84d6095a086c10d132a274c0db4891979205ac4484aa7825a04ac1bf48c596f22dac4624721836e1c0406787208c470c3431140c3815e030c3354a598cd6203c2be8c6914e128e65e4844314711c6e292871a8dab01ec01786d4948f14cc39682c6894f0a1c23084a6947728b444486c1134e0b9c2ca85b5119d279e56289e6946f2f2c5bc85a1034e2f0a457cbcb09722f2c0d385a08d8f16d436340998a7a22bc2e286cf0a32026243cc879178515b65b587cd190215b2504c3ab0ced276e29e84948dab1b5431c48e7941a149456b88e6905f190455a480796f20d145e1458989ae041c41744b1941a2d3c56988070b110ed65e483b508e104164ca8105096126ce18689b292fb14fc574831680df289c037441390ce30cc20942c385862f2a45bc37b1785184e2dc8579141a191c29288030c251a565e085bb1446))) (q (ReplayFast.packedGroup 6 0x18221f7c537031a12521eec17102e60e7425482a501621dc415983bb07de0fec1ee8983154d26be14f8b088ab7156c3b649a38a4e09d23d1c5c10f45115e2e287a2887b2f2421e8456886723cc81085110bde015428a8ffb081e403421945998afe166240fc387103d0f564db83d48ea3123c80e4671929219c21a3c41714610d0e1a1834717a91bde7fa86f68e8b3fd43a2403180622b4410f47458ea207cc2888745004e096a37bcffb1345117e2f686b70a2a117a190ca2d0dee0462018c0310d160c8442949a58aa2172a2fdcffb081e1d440f9852d0bf5268e7fa875103e614443a28275004f009c2fe879707d2401a4cbcffb0ea1264e79284170bd125f635b897b8a2a1efc4bac5f911e625be29690210bf709d42888526851f3e64147440f881e17ea4a7c40f20251e5e3cb85fa8ea31e5c80945f19f123e7a2efcf870be1143628685de8bbb14342ee400b80161772296d0530a5916be82985ae8a4f414c2934745a0aa149a27ec9e10ea1058e0b18bc881170e9427e40898112022a39dc39d0e75135604484d48de30c2c31445d98e8a2f220d4c1a917850e8e3788bc882d30e8c0b4447f8bb211fa17ec2fd124d018e187806288bb0e7422e894e92af066c4ab45d79e22175a4b3c91f1edd258e452891292bf26f47b7495b829a274a3c4c9fb0f11253e2218a528bd73c44792841713ad175e78c89bc8aef16e404985768b67175c2d985ea929736543318d92924f3c944908926928f3c6c796866e90cf126443345a5882e1692498c2cf1245249e20b89ae924b13540d9445f8f7e415422f49238aea253c3af490b90c60a521d7c2d308f90e7e1cf83ae90df2f2c5b5886e920b2d1c4a6899691f72f2c52283c3152921564bb885490b727fc42d4577812a15da46fcad10dd921a673088691785232e18384bf09ed23061d287c288d7092414042578506092412b41f797960ec40fb43af861a125c1d74017802e11aa35ec2ed0d790d062e38340915325345334341972e0d020bcc88702f20c2217ec92105f9229e78c870c90d3263c43447db931e25da1abc24906ad1c362cd87da8daf2f241d2870c80fb092474540199786006403e434192c20d02208c4110da901a6705864100d21b5a442c94d1669183618683690f5910965e18e6106f6109217ec9af05fa183243dcae10e4521a6734885586f6223a287cae9035513f61d5850e82bb03d45e14013948e2572007cbc90026003c0ae84fc909f00942b24163888a058c3a2483b83e6142241ac7ff13ed05e60bc89aa868327fc1a0481d96d619f240bc07f0ee11fee5e1896f0e95179651885b30bc91f7e10b88c08fb726bc30685b38b663cb23ecc5d117811e5657584368f27058412f82568f1f00144b2472782c21c9a3c1c95b13451e0628f838281b306dc380851f01b2198c2ab477b8a4a173c198475193e627bc38b473f90561b344b2471b835e20ac1254331805e0cc40d9404782e6011a378c39d08b62b3236bc553131d1b561ce83de8c032a844f3860084d309a44d2892310761312369c0bb0516092a338ca1f019d16364bb888f0b1a13661bd867086032f046be874d00d106a60d484d885ff0bfc180454d8a9a1c02363ca2d08d11aee407871a8d5713144c541ab943e06aa34fc3190ee2250a338ce5f131519565e18e6106f639a451a46038c0606ca06ec0dd134a248c41d89d88c830684584463f9bee154c51445db90e62d4c46586708413176c104460d9e92249a2f5cf49126117967a485ea8baf3d1c49845d38fb617922cdc7db1e65130626085e484df3a04137458d9d021a7a118c2311cad156e1188e58801708c400540a5814a395a2aac0a51cb11436052800a84d309a4286429f84d20a7a06ec0dd0a19035e2238aeb086d035606b80d4882b2b5c20a42a185422f2201fc3ab007d14ae36988168a0b251c5e544fd920a2f22045c08b1109135604586c68993207432a44a1914a175a0c8c6cd10321ff43fd414d94a20532010c443162d007e00f802082d306440b4446588ca2f22248cb6b146d11fe04186d488fb0e7c378447b811a1aea05ac94f09f902c605a80b088ef021441a447590f62f2a21fcaeb0c190cee526833a8173288c4b140238172008a21cc94b10d110d6453859a882b1a4c317887316a62a221e9c8a912be1e021a0c8a50e7d0cde15f83c4854305ac30a42098bba0822149c30b0ee1082658682088343037414f4189906237da0c1cb79057d05be4448aae82a312b424c8462829f16b44ae413d89720852079c6d7105625f2058c30f09a901364dd80f3135900fe1ce814f066d0096366816f1792170c2df8b6b004a11ec23b8ae90d4e060a012c0250b7e170c176816f0ed21af4026894d179200fc44485c718d62dac2e9855b127a28bc55786c110120e9424c86a701621da45e48a3915d61dfc23a8724816307ac0be813d02a225ec05841838ed20bb42c6847d067e1c940968475082a0f841ee8a0d10ea2c5a0becae90f6505be2df85c305da25343a881b2809b170c2df8b6b05da00fc5e485d3031a2f0c105804d03661a9c176877e82cf004c0d0404d9112259c4518ae9009a033a0a7c13305210536353877e820b2b6c5eb40f9872a2f5c56f8924816322243608809029e2474028c0b111f500fe36685c70b722f041c685bf0b8631ac5b585d3020a) (q (ReplayFast.packedGroup 6 0x8c0328df70112039c6b48bc9073a40a4221843701e104865068525084214940f58a0d086a25343668ae916d6089c0c98711109a16140d98b9316721a9c16687230e4a0edc37383eb02a60e5450d81cf036d03c6366844315d221344a68fa51e4a392c4d78e53053e02943b6865517860dec7308e691c1613142a9898b10ba24842ee828d13260d1c1ce83e916d6089c1f6815107be104c15d82631eca249c206867d1ede35fc551894681cf171c5cb865080cb2f0c4188bc880472ba400c8bc3011225343bf8b6b11120a4435084ef0b0a2e4c5c68b390d9a213412482cf099626b45178a1b01020fac078871e803302243f58089003201945e18bc9032a008c1058b43129a2064416888516be2d0c21a8a0d10e612c41ca84ff0f06087c4cc899d0c062b8c48e833b126d008e4a68819105a2ba45b5877d05222e34556842b043e008c50d84be80cb00645a180890fd6158a00cc0890fd601940448c7d035e2f0c5e480e7073a04840c9847d10ae0c6c00c88030fd21dc43e28a8714ae2834292866713a621ac1f985890dd904862778b6a8033111400c40e7929a06bc3bf8ae916d6222435786a1052213bc16784cb09ca26b4517808101ce0d5a032c0890fd6022463e8bc317921fa43ea88311282147c26b80e115d214dc4448b6b123a13bc04d83a510ae0c6c3b88a86804725340d7822f14ca13dc4d64019978604841ce81950d92244425d847d10ce0ebc0328019112a008c0da41398ed21dac0c989d281132f245e1808902c2063c4b68bc10d0d03a65748317156d022609c8bc10a7e0224324872d0a3e24bc2ab408981d20224412813917820a5c1da86d1088617621dac0e9011204e45e08b43129a202c14dc94d0a7e2ba44448b6b09be2c2c0db4297876a2d0c4a6880b059e22245b58747036d052e3b887c2827302244a680bb01d23d946b4829f1c9602944d7876d1d1626a47298e0b1bee13142a9858d124e2d0c1048993070a3c945e18e61084a0dec0c7828509b625b44a381f30d021b447b78757027227ec04480bb1786063c142868112da1b443ab80e9129a2d0c0a541399f4a3dec2a2880b0bbe3e0c35b805505320a6c20882970b52169c6bf81388823253405d8b43029624f416990290d19052e4818ae9148a1a840a543b595d2291401d42b98ae6147215bcae90e2907e60b883b483e705cc060840a82d305c40b4414b91122dac4198aaa827314fc574896d0da2137c05d8285129a1a043ab881c81132f240a581f3027202220a5c14b04be05845e085f7031e2f0a0e6cf830be206a42a2414b827207cc04481f302722f0c5e0818f12da0a1405d86810da2149457482b911122dac09d81aa82730e7438781f30f3a052c0fc80e91eca382c6b48df7098a3a2c2a98e4b084a26bc729858d1e363c94796866f1ede2f0c1bd8e61205235fc5e0829f014a1db44d48927073a07cc4aa820913260e147bd85450d6e3e0c09c85a51296073413141f981d23d947058d691bee131474585531c9610944d78e530b1a3c6c7928f2d0cde3dbc5e09029053e02943b689a9124e07cc1048993070a07e42d585f1027106a63df8ff50bde015413e802682732f0c14289551fea3dec2a285df0b520a6413e828f004e12ec23e8857065e04e40d48173075d07360e68413095a1122131c4430f4a11b415b841084b31c640d941f383e6058422285830bf602fc060817483e707cc05d8bc10d0d07ce3438511200e03a47b28d69053e392c05289af0eda3a2c4d48e531c1637dc26285530b1a249c8148fa51fea08244c983851e4a2f045e18425031e136c1428f1b12da0944796817304b2098c3378f6f107624fc7bd85450bbe3e0c35b829900aa14544798ffb0bfa009c0f9900d09320e94144850909721d4241dd0071f4a3fd47b281f90b5617c43df88f3099917ee12f8161049e2f0a266d0071fea3dec2a285df099914463438d69053e392c05289af0eda3a2c4d480e91eca08244c983852052394c7058df7098a154c2c6892717822f0c21282851e36257c205817102e60fa47d283af08191126167888c81d303a45e4440d9fea3dec2a285ed0d6e3e0c28a87bf00aa17ea09cc285031e04e219cc6cb066103a60748bc10d0d03a619c8bc3017603a21d9c313062a1dc219cc339129a02ec2248369178602c40c782851062039426d896d0a22094436881730ee2205412c82a507660abc1b08389081a2d0c4528ad710e6239c408890f05cd1036254844308190ce605d8bc3031e0ce4412c87315ae295a390c1af0d0119162dc882b0b1e191c32246e98e9a09ea346cffd129e130c207896e84270fac11540898a7e0534574809901120c820a5c53f15d2052c04486cb064104e62fb840b0f52209409c81bd0425169e2a98df71c1635a42d285070d1a1ca456b86e882972584513853f15d22dac444808906421a9c48e84df02de1b040a587208b4b3c942d24511831e25b40588293122509d6105827501d113362d4851500aa0a5c2fe8ffb0b4e20ea1fdc71509990f7601f8ad281b7097c06d43398a4a0a144b6868107b909d605d8bc10d0d009e7fa8ffb129e07cc2888527004e09d20a0c4a9031e00540a0413b8d421ca4550813b0de503a60c78525029a1a1c5e0828508161a040b881730d0e2f0405882a50ee20ce404d800113b606cc08c80e301d2) (ReplayFast.packedGroup 6 0x3d947258d69135e394c14f80a50eda19542ee828d17860dec7308e6901ce01f444785d3070a00a412485bd0e9a1514803855317923fd470580bb018202fc1318d7d0aa2109478d870d0bde40a433b8df7017a19bc7b787ef01e209f44ba82991ef63e0a09dcbc306f639847258e0b1ad21094475822f068e0482078ca0d0c6e149480c901b083e2b0439686490a6625a4503860b0aae203441c820081cf14945e480f1074a00a45b5894d11c2039c2dd813b0da21b2c3e1832b150e15cc3bd413b80522f0c0c781bd0535039e0148bc3031e2f244a68b6b01e223840a980db1bee3a2c7bd83a51ad20a7c72580a5135e1db42ee8e530caa0a347308e6906f61d342a290070aa63d947fa8e0b1f4a039c6be813b10ba174c1c288eb1e3602f4386866f0d6e3dbc3df8f8311e6052436890290f8605f42664149978600a44a68b6b11c2063c574814882fb3c4413d41538a4a0e9436688031056184c3808965117a035c376414996d625344448b0b0d8e0a6c4b28627037903c67b28e4b1ad226bc729829f014a1db432a85dd051a2f0c1bd8e611cd22f244a68b6b00520524745888f0ba60e140c780db1bee28343a68545200e154c7fa8e0b04c6109478d870d0bde40a40a98a230b7618dc0be8d7d017a19bc7b787ef04fa03c47b28bc9129a2dac01481491d16154c7258e0b1786098c212837b1ad226bc7298e611cd2223c78d818f01b637dc3a6815302fa35f405e866f1ede3dec7c140f1853203c20dec9690e42291a0beca0d0b7618dc511828512da1a04368879912d2188430f861b058e1ca44e6870082a740a45e1837b1c9635a44d78e531cc239a45e4894d16d600a40a48e8b111e0a7c052876d0caa3d942a98e0b04c6109478d870d0bba0a342e98385031e036c6fb874d1f4a054c4a6896d0da2053444484d50b6e0c820a9cd7d017a19bc7b78f7b0399052650686cd03d620ac3098463081223844b28b390e6903c64ba841f0ec21c844b44029978202ec0788029179200640cd8bc117860a143408a09160e0e9424c894d071a0524368817102e62bec144839505da171428b87af08921504394865910a607b40968a5482932c1c4a68943150e1b344a08525059903c65e18bc900522f040738285033602ec340839501e104265e081090fad039e00c889b10ae0c6c3b881490176226c42b831b0ee20e642748a15033612645b586cd004a039c1d2889b10ae0c6c3b887c281cf149443b8107072e15fc55381d904be1bb44a081350e020f5c440886b01cd05264a18bc281cf054c0a4402981ce2f0c0148bc1050a063c05d8681072a026417640fb8b820bb2014ce4b1ad20a7c05289af0eda154c70580e700523c445048df7098a394c4bb81391eca2f0c1bd8e61024221744538f1917820a140c785dd0bc613041c29029149e3e9405d868101f61494333895a81f73a2c2128f7b0d223dbc0e640e797862f040738285031e02ec340839501e325340a6879d11122492073cf651ad20a7c72580a5135e1db42ee80291e22178c729865509820e147308e6917822f0c142818f06f62f247d280bb10621a04090885d1e32229c07885250cce039a078ce8b11d63dec48f8f6f20520732073c94d029a03c2014c0fb1792110c00c8bc300520eac21b894d065e0bcc17a865880532f0c00c8bc9178203ec073818f129a2ba43bf8291065e1abc3e98bc3042e08645e08285031e110c1c680bb04a200a40df81bd02fa1fea073cb6b129a2e5c4368aed0ed6039a07dcd69053e392c05289af0eda03ec74589a904123e946bf8bc10a8a401c2a98f6517923fd47298e0b178639841bd826303de21542128df70ba63dec78d83850e1a17b435b9029039a25ec7b79019203619bc5618ac513f903ee00c8bc109d20d941b783b500322f2422183ab086e118422a80fb046e09145288a4f052a200c5e182150a8e15fc43b43b58032200c5e084e9142a25340a68525084203c21d7c8031386242c08343398a4a1b3c19c43958b821baa1abc3eb11be2f5a1a3c00f0cee0e9c39341ef831e0a140f743459672159a19dc1db0a8e2054553430188362f2a171c0bb0c190b7616e82e307b504867058120827735a409d42cd826a112214bcd69178235f437442639ad2131411789c51bed08be6b4830083e712a431541cf9fea3d9417e8f6f0bbe3e0c28a85f10f7e1bdc02a854480a724e40db401980a600645e18bcb0d0e2f0414280bb1792256426d81f305a504ee5e08d7d0e9a14c2029c6cd00322f240e79029082e3c946b4829f1c9602944d7876d0bba3c442f185e917960e942a28e531c162f0c730865506f60d141bc88c91cd223347bd8b791eca28c457488890bd617b4029801917960e9424c8489088a225421740539bee154c4018525098a262c09d885d0bae3dbc0298fa5114a19c20e7cbc900322f0c5e583a509321224221831906361dc4217417d930e0f6209cca3509b209ba00cc01917821a1a044ca2b0b0100660448019027104866fb85530d5503c64e9888309a9039e2e389fb13e900660448019086a2834401852508420bb2011d01b083e2a3c0be40199792008c4a68019178602240c98a0d01ce082c40186cd0a4a10844e9871915d20094426865116061122073c95b004a15cc401887680cb11f45e48445112a1762011c70b0032022440181210032))))) (q (q (q (ReplayFast.packedGroup 6 0x3de12a86810ee201ac28181e50675039e7d280191792008c33b85251ad20a7c72580a5135e1db42ee837b1c1637dc2628e530aa625dc51a828d031e401c2548ff50d6a09243668803066a3dec517838d070e2dac5e08d7d0e9a20ac11e8a4714ea174c20f80e7045a0034185814a81cf3c4478c859b0bca40a405e802709160c3450683590c120dac2bf807d0e521d0437c40bd9ad2154c00c838d17821d346fb8e0b1afa08f47888f19123e2a8c73040278b66009a03ec1950de61bb4096898303b6115409e40278bbe25ec2a286b680473fd40118bc91ef615147b28d69053e392c05289af0eda00645e5802709320e940cd84830e82124405e8e8b1352082472985531c1619dc6fb84c50b1a174c1c285ed00fa3c4445386b704fa3c648148bc31cc204ec1bd891f1ede3e0c14c86f7051e16a4037829680fb2f240118bcb09320e940cd807d090502f61d286cd1056291c309895d0e5208a4039407d874a1f0c0b8817305a501ce18d83190315009e5e18bc1050a01cc013802317922f2c24c83a50336120c03780231796066c5e483a50e82126424884830d9a200c12485c70f2627ec083852506360c643b88397026a250438b89e5101101ce5e4802317960e9424c819b09061f0c0b8817305a501be18d869e804f2f240118bcb074a12640cd84831782006405d831b06321dc41cc8525072e2a9c5e18bcb074a12640cd848306360c643b8866d178202ec1c684e90b42123414284a713a21ee403980f70442080c027819715f5008e00c8bc90046009c1ce845b178611f442b831b031500d602381b4805305c40b98afa804f009c6b4829f1c9602944d7876d0bba394c32a828d1cc239a45e1837b1792008c1ce83e90032116c7b2873d031e048442e85d3070a01bc78885251306229c0149029132a00d47d2873916d62a6c05c82ec806b25343a68d69135e394c734812110ba3c4478c8525141a37dc2a98f651c1610347b78b6b149e294448f84f3093618dc05e8d7c805300645e4802308b60e7403789830a4a2f0c013818f0e7a2f044a6828501761a041bf811f132a04d4376894108921cbc3958b39167e2c04014839500f900a601380191786008c5e0894d1792116c1ce806f1306063c14280bb0d021cf44ca89410a4a04d42248b01167e2ce458286ed0e5e40a46bf837b1c9635a44d78e531cc239a4090885d1e223c6414f80a50eda19547b288a70bba0a342e983851bee0fa42a98e0b1f4a10340148f6f1d16247c0a28651093620b401a406f80320be4011402780322f246b4829f1c9602944d7876d0bba394c32a828d1cc239a45e1837b00460e7422d85531eca3fd4705806f0e9a1cf40c78df7024221742e9838501ce25544fd85bb0c6e15145b58a23004e0be400c40279e2214944c188a71e3240a44ca85ef1ef61adc13e80bd1afa126c48f8f6f1f060a64013828f0b520a5c7458803172e2bb43338a3c81cf3d947258d69135e394c14f80a50eda19542ee828d17860dec7308e690032008c5e4806f0e7a048442e85d3070a382c6fb84c5073a0fa422d85531f4a25345b58525130640a41d189951e22229c78c840d1ede247c2128e8b1006184c09a894112b902f605d8285037a1a04530406f80322f245e18023073a116c5e0894d00de1cf40c780bb050a1a045b5852513060e541bf83a3132a13f4376834509de1f34397872b023a2cfc03ec2d9005e115c198406f97862f240118bc101ca00644a68d7f1ad20a7c72580a5135e1db42ee8e530caa0a347308e6906f60e741f4845b0aa63d947058fa50e7a063c05d828509d237dc090868110ba2dac2e983850a4a260c55380291d16054416e8f112052100c21b88a71e32103411b844108763dbc0ef891f0436044424d40299eca392c6b489af1ca60a7c052876d0caa17741468bc306f63984734812110ba174c1c2802307d200644758f1b0e1a40a41d189670819008e0738029004601bc5928b1b149e294427989fb0a9e0ae4017406f9792008c01480e7164a2f0c7bd8e4b1ad226bc7298e0b003228246fb84c50aa62c6c13f8e8b0b1a0a7c052876d12ee04e47b2813b1e361c3473085dd051a174c1c2837b033612645278a5109e640a41d590071fea3e94037889b12da11e40b88173051101be2a286b70f7e1d342a98f651c1635a46be80f1017a10cc337899e804700a40738a4f14a213cc5b5894d1786063c0118a4f14a213cc50686370a4a3a2c03e86cd100620ac33384c9037a0bb44ae87290151008e01185cf05da15cc28e8b1900dd008e7d2802901ce293c52884f3141a18dc7b28e4b1ad20a7c05289af0eda154c7058a091bee13147298977027217741468bc306f63984090885d0ba60e145e490290a8a401c7fa813b02923c6c788870d088617bc4218f7b0d6e008c4bd41499f4a2f0c1bd85531c9635a44d78e531c16039c5048df7098a25dc730812110ba3c6414f80a50eda04e47b288a70bba0a342e9838520522f2409d85290cde3dbc7bd81cc81cf05247b28e4b1ad226bc729829f014a1db432a85dd051a2f0c1bd8e611cd2039c03e888f0ba60e1401482490b7a1d342a290070aa63fd470580bb04c635f47bd84250bda3c6c38686b704fa03c481488bd0bf237dc05e866f1ede3e0c14c88f32042142480e900d1ff601547d288a50b9e12040a683208293) (ReplayFast.packedGroup 6 0xd62a0813080473fd417e8f190d6e3cb43df87451ff601547c18f6f082e2682004c0191792008c004803d08b60e744c183a10a4a12a40fc8437006a1edc220843b03320c3c035833503ea0cec1c58215178500f60048bc90032008c01e852513fe01045e181690b760e7422d83a30cee0e843db8995130600d407b850314660e0c09a8a7b0102150c1eb834a80832f2c4ab831506261dc4201403d80122f2400c802317822f0c20183a101621dc201ac7710859009e36686d10815007e2e280fa8013008c5e4801f00122f0a00fcbcb0336113a00ac0bb071a0cd2004c0191792008c254818f006a0eac1d383a918861edc00a801f13fe149401e85cf0b76009c0cb8b6b12c2288c470800916d6063c3688771038601ac2818081080a0c2427581b307e6205438286808013127c12a871b086200243cc842907f6193432586a108e6208c0f8817f069e2ae4082403d93fe0e9c1d487b7031e00642548bc1071a02c414281970aa21dc40cf8681007a1b340388047009e127c3cc81070fbe0574331808b036a1f840028b26804f25840be401f831e04ac12f814100e2218200acbc9006a0e9c1d487b7188600640118335002a0c3c3b882f3086100561bd8d69053e392c05289af0eda382c011818f00322f2401a83a707521edc40d822f1ca60cd41c3838b0aa625dc51a85dd051a2f043a68d7d002a37dc11e85d31ef63e941d290071fea08b442d83591e220dac78c859b0bca02f400f868104ee40a42478026803f14947bd8bc9074a401c01184a91fea0e0c2bf9029004e406424783c100c100561d383a90f6e063c254801502c2097c09381410aa2127c38d801f0d6a1b3402381b514ea1e3a01ac18f00322f2401184a90cee149402f89ff021e00d42de80bb018202fc1aa88a5178213e44b080410f6e24ac0ba8771024a08cc223825311ba2054304898880bf00645e480231ad20a7c72580a5135e1db42ee837b1c1619dc6fb84c51ca6154c4bb8a35051a063c80384a901ce3a2c2c685d302222f046be874d04723c6c2cd85e50242030405f813d123e052403e881500be008c0c780191792039c7258d69135e394c33b85531c1637dc2628e8b0b1a04445e0874d1afa08e478d837b053e02943b68977146a166c2ee828d0ba617948038121018202fc09e891f029201f440a81f50b7a40a47d282b3077603c42538043023609dc11f87030b05046e12986d100322f0440a82eb031e010c5e48019094e008c25481f50a4a0d7c469836b0236006417789828237063c0a8843707b611540968bd5042a052a02fc771023e06c2020c9ff0a4a006400082b305962dac51180b909461b0434782ed036605dc30c8a190e021e6430789830dde20542bf8ad8806b063c2548019006a063c00c84a900020acc18582a705962dac4a4805f102a0954340812900821b4414280031782173c51180b909461b0417681b302ee1e3450c81b71306219202fc94916d627fc292818f0032054c3cc86090afe1f7c02f838d050a0654511861b134d017e5e085cf144602e41768618806b00d440a82550d0207343b84035821e065c5e085bb0b9e27fc292818f095228cc1c187990afe193c3ef81bf061e30ec1a9877108e22a1c196866d0816017c230833b0882086410a82ff03c60e6c08d8343006a0a920dfc57f031e12a44a48a23037e2dac36887710386140c040830907fe0fcc0d941bf88e22a1c196866d08c20cec22081bf0429073603587050a0506fe1c381bd86c60d820cbc18f01621dc44b64195821226440da415396d614942e285c113d21a3c17681b3134e2abc3c683f314320d244c18940821f27fc292818f09521ad412486cd100601c43cc81070fbe25240ca8b6b04920004159830b054e0b2c0878b970b9e14ac0a9410f97820e34142810e832b05f45e0838d01620a143b8810f150e001409a8941036d05f65cb85cf144617fc500827e82a702e40d9410f821206d4025810f02b9054621d8703154a0854096814b8a8e07ec2bf8731053a183a078cf7b1782401c7fa802701e1052600c8bc9004619dc6fb85531c16039c0888bc10e9a3a2c7258d691afa08e44d78e53098a163478d900706f60a7c052876d12ee28d42cd85dd051a174c2f28121018202fc09e891f20523e947fa896b061a0a947bd81c716d6009c80c901b158a28ea03ec0bf018216f40c784a903ea05240fa85bd205204445e08fa50cee14940c7900709523fd41dd8f7b09ae2dac3238649083e009c25380430296115417487c906be01f41b586d1050e094a03ec48b03ea14940c784a906be234c1b586090afe01f4394874112b9052e21b8983085a110421d8aa7046a2a920a4c771036205d4238866d024a1104230821514a904f6221892b086e0c2c1dd813b85d21fb2090d0291f4a063c7fa8335070e0e2c7bd8121123e04ec12a868102e205cc13b82a506b20dac247802700860a1c3818455086d04ee090891f1ef60cd41c3902902222f047d28ff5027a0cd41c583870a4a063c254830b0776216c1ac82e907060dac21b89830afe04ea09ec13d061a0c3c01387712032406c20e832d0816108c2208286827b0cd41c583870a4a063c254885b06b20e0c1b5857f05e610dc4c1813b8876085419d41218f8608b40068292823f049456440f7831e12a407b411d8b1e1012088c0bb1035)) (q (ReplayFast.packedGroup 6 0x41c010801f106a2f0c0308b1b00ca1a843bf4061820e0084011806117922f0c41a88f90bb60de45748889028901861d28bc88047041c0108801003e2f241d28061190a2c7403481930112008c1868623178612ec4ad86870ae215245e080df142a258c17b82490725037e292860881130184010802480d3008400f8061020e2f241d2880117860094011830d092e1c1c012880100462c4458d8b1d00d20384124804680d323845e08249008d008e011857d141a034a030c10700422f241d28801089e15f45068089022a007c5e18f7b1792113c50681070afa008440085c70fce1fcc7d280690042049c0308bc280d3037c81480688113034c308808905860c741e281830099049e08a8bc3020e00845e48131114604d208ac1070cd6007c0108bc9074a113c534810717861b3428d8a0d0afa20043f385bf122a0c7406f82cf078a190c15f886315d212fc0d98917062d037e29080510c0e037c16340e1978215dc41588fe81130b3c506857d0cf206dc0958b148043041c5e180211792022433d8a591781022640785250d160e94112837f088e2a12010c089020e2f245e1801f00422c4458d8b1d16060384083801f1792049c0b8817305a60452093cbc3020e007c0108b1d1622250c5e081c91475038607086d102e205cc169807d073e1a1c4448bc10f1a02ec1f7809b099503864a18bc10d0d01f6292880f094a008c4b9857d141a29c4070865f00a22504203875f030201f208aca590cd62f044f9889a81132f241d281610ce901be2be82cf024d00865e1810717920e9452c8bc100de0b0a00fc021020e007c012866a803f007c0838bc30112203c3438bc112861b44112801f0112041c5e18bc90d0e2f044a186d1004209d44078ae90afa28344a68b4714e21d7c154898d022a101c0db888908f5022600f8bc30ade1a1c5e0407d87961b14577821e804728344544021820e008c5e483a5004220d436b88950585008608380231792113c00f8089114640a40948fa5141a15f44008bc31ef62ba401080690a4214dc06986070cce0a5406f882e80d335a44d78e0b0d0e35fc5e085db1eca0e9420b8f251e220a7c09e80950a0e1d94730850d00d2156c73485e30bd20e1403e8553031207a2010c8a3074a20043168141088e008209aca0d0afa0e9440084bb040a0c9421388b5113a0a540e3895102c607da044c0231792113c08385db026a22245748089028a20d2044c01f026a2224574847b0d0e35fc5e080230112401c5e4844f02523e9408385db1fea15145068f65074a105c7928f111ad20a7c5e18f7b0292008c09a8061178505264d785550bba04f404a85070eca01a481484fb0bc617a41c28e611cd228d42f5845f100e1d0480c901b041e033c1e28ac11062286c5a887850ad1051640389e70d9105060ac86d680fb09bc42e807c827b0b3c506857d0cf206dc18e8a1111f904d61808bc28263113c50681070afa0e9425d8205057e1de441e892f0a6e2ba4362412b895a23f2010c02112a20a5444e41298b8e1b62061cae9111200ec35083ab08a62162011c01f1e4a105c7458f111ad20a7c0958df704d215542ee83d10bd2041c5e4844f1eca176c52c80c3070a2f043598e0b0aa613144c784fb135217ac09488a520523e940114129979204ac083844f018629645e086b3003e2ba44448f651d1635a414f8df704d2155470584c50aa6263c27d89a90bd63c9420b8f110bba0f442f48385101e15f43358a0d0bb60e9423d902900463e9450f87a30dba27b41f281291186111c3218a850449008e2a285ef1fea3dec35b827d004621a2095cbc9020e271c52c8bc080fb3c9403e401f820e007c095894d168e1d4c335884e8257041c00f812b020e007c5e483a50cea225448a866a8257292c52c8bc1071a19ac2de8801141a15f453887f50fd22f2444883a5089e00a446a8829150e20d43bc80cb12a20ebc0db401f820e2f0c52c8bc10cd6203c506857d128604ac5a38bc900521b744f8801f15ea12043aa412b917a041c52c8bc11786250c368866b0afa203c5068bc9074a00a4227806f016225241ca86dd13d228444628427044a20fc43186c3065104a6292833106721d22093c86b1209049622a843b086d048e2de85b90d6104862b88350823f2e4c496411b84be09242ae41119782288c2b0410f95d600ea083c009104904165bc8afe814f35a413180a70fc6382a07dc7a9067902f640a88030bed00260048071017a235c5e540f786320c6c0b286d281cf13ac55f80e681e30e9c3e140e7925213aa05ec0bd00e200242e58bc916d62224516844311221e2c57583f1007e0d3429a84cb129902f65e4800900e202f41ce84430c5902f605e88030a4a199c0c9895a817b00245e087e3179101c6004859300e20024448868681630e942444061911212645e483a5100e122444c86d700c101f62eb81ce80e32f24004807100fa2f2c0ac86d680fb00245e0807100fa2f2c1d28889016222644038060816301c45e583a50932066c24140619006283429284210c5a2ba454383330c7601840a2829502462a7a045c389037901f63f18bc880e32f245e080090fc6064c29288030cce256a035c3cd0e2101865068447004204d4376886b0b11017e4a68981031a05ba027c46502d62f22023cb97071a0cd2020c94d0f9900f6324872d161d) (q (ReplayFast.packedGroup 6 0x7c5e540658236265c80383e9024d007e5a2801e80a302dc02889fb12922f2c5a381ad0afa0aa403280d317860a1407880a680cb2f2c4a489fb0afa2f042dd840101121c040a487a700ca1414350868b0eee2e2c5c880e70b2d01465e480b700a2003c1d28443150a051c0a5880f044a252416784e480a302dc09c8071028e01445e14071978604e40c38139050a02dc5e4814713f62ba44448a1f0afa203c0b4814b0336252400781770932110c1d288b3085e11a44d886c102e202044da89b7059e2ca43508071040e2b4c40c882d15421ccc55c8984830f0a14078407197920e94007844309322ba4444807115a6279c15883e1039623ba0bbcae9129227ec5a98903156606b435081850e49052e5e4805c82732f2405b8949001e2f0451185bb023a04e422183a500ba2a0c542813d1011051e5e481610dad02de0998bcb028e034c05b86d1014d051e52c8bc0818f1a845598729018d04ce5e4800f0afa066c09980bb0932110c1d2805d14721d04541842f02e605c4014880f05a60a24241893d01360fe444485b110fa05a4569814682772534557413397822f0c0cd8bc9001e15f424c8443074a1f0c3a08a83150a05cc0b8813d05a6203c2418a110392052c0c485bd127904562798a06821f063c5e48161021e061a06fc1c901be05cc0b887710aa20a94378813b086d037e0078bc90886149406f8015178200345b587c3022a05dc24f83a90aa21edc0dd8335019606cc51788870f1a2a7c09984cb007a22c4463847681bf003c5e4800d0062037a0dec14d11e21d3a05bcbc9001e1f0c05b819e83732f24460800e8353004405d8771033d06963f5826c833f2f2c5e4800f0c2a1f4443740d397922bca028c28513f6203c5e4857d011e0234048851f00a2034c0a487890baa214417283c90da205cc03f84dd03621a0c4e54199874a1f0a0cacbcb129a2d1c5b58bc902d6003c30a886f08c606745e186b1018202fc5e489a5001d06263c082d0830f097c0b085f682530eac21b4109898e0422090c8f30f2e0482078c00f1792110c3688a85004e02de07883a90f51008e4078ae9001e2f0c0c78285016e203c5748a45168a1d5c01183f70fa61d8a05bc23b07c604b40e284dd0fa608345bc86008167102c0dc8253016602dc0e8855107b503c65e480f1001d02264fd8088824f103c090c121024e268a08dc9bf0bfa046c094825a82ef2f2434d800e8253149c090812902ee1b7a0c2c9fb0f3a18cc2b982a9131a2974098418387562914339411382d6044a0c0c79d02ff064c53f417d83261d520bbc4c31fe9002e118800a82db147c01e40d994421602028c08f00a203620b4c0511231059621c81b282c703cc0b641478d82051a0a9ca1f0f2102262e2808882972dac09c895d0c8e15f409c82cf095e052a0a8cb6b129a04e437c414b901e100427987dd036504765e08647023905262dd8a6e828b1dd415f414193f6283c274413d89be316411340db835e036a09cc80f12d104d625d848b050200341dc41318e022aec0db412b8fb604e2094d02309a1049e81085ae82434084268411ba05214b208ac3ab085d043e0c7811a80d701ac5e5410988962112058c0b11795041e22d810e80bb2dac403401780ba0022008c011002d03ee4a488d481c3200c3ab8a99120501c61d88bc3034e0a1425d86db02d2215c07d87a9102e01c206fc7710e75003605f800c81b71a043ab40a7901e2d1c4a68a0d044a0f14053894080630abc01840cb92d6258411640a7801e234425240898a3219a203ec72b0e5e1532038cbc3031e08340e0825080df147c214403f8cae00fc217400f9786063c007406988f6099200fcbcb148a0bc2007c00f104a01c4400801f179614940e481930cce274a032cbcb08020bb4437406181760cd2026c37d11f501065e58b6b148a2d0c4a6846280630c2c3e0400f801e0024412400f801e19aa010c9ff101e149409081d70b9e0bb45b5879f00420f3c44380e70f19003e00789f3003e003c2e285c117962584282402193fe203c29281211501003e018880f17922f0c00f8e8b1f4a40a46fb8d690c7e1aec2a980651352003c010896d0da2089405d89531c16105c788829f0aaa17741e884c11e4a23345188bcb0a8a3dec0208f190bae16cc35b81a91f062dac7b7804d07de3d92020cd69098a21a2010cbc10d0d003e7458f111ad20a7c018863f0aaa17741e88bc90aa637dc5e180651352130435d8ff50a4a203c814800f07563e9400f8bcb1122382c03080bb071a25b400a8af7050a1b447bd8f65094a08942be8545168e2964538838510d617b44b98d7f02121c0428381a5106e010401040618062203c007801f17962f0420082ed14a21b3c112806080832f24521845b0da21f2a018c00f07561c3a007c01f1796003c018880f17860104007868680832f044b680bb0da208945b5804107de0132020c80f044a2f2c5a3894d00fa0102026c80f0afa28344a68a7100de01340db40659ad20a7c2aa84fb014e263a018c00f178619ec5e08686801f007c5e58bc3001e203c4488a59178225b405d838d002a2bdc3688381044a22a42be8b4714e2250432f866112e22b6c5688377006211d40c38185019501865e58b6b0b6a28ec27c83c2801f2f240078677074e1edc06d4023901e1a4c1604021914e401c4be401f8046) (ReplayFast.packedGroup 6 0x1742218889033624ec18683a5089e2f0404d815115d22b4a00ac01515d222245e08a2d0a7e0474010404d801e2f242218ae911120f72011c0151112247436082e680430b9c48e401f803e008400f800f15220142010c19500a1007e0108bc9001e007c0108bc9001e0e9442f401f9796058412f801f179600540a98021001e01343a98add08a1007e00f801502a606743aa85f7115a1d3c5e0401f803e07cc0568bc1021e2f0a010c021004600842e08181009d008e5e581c917862f2c4b085c70b762f042e085bd002a063c142832f04a2070405b87b080432f0c01080a7001e0aec5e4844300460e7436a83ed086d008e011802106822f2a011c021014e063c254800f05762f242218bcb0392258400a8889015a2f04142832f01661b440b980b7038615c43ac85510a92008a05bc96116d62ba40a98a1f111223c419f86a1019d02b600a84010379029e5e5896116d600545748153143e222400f87550eee22b406380ce80432f0c5e483a51292017400782bb088612740cd801502a6287c44485e70d820204027817f02fa04842b88bc1050a12dc08d86d10045005601080ad03362f24007866b0b7a005433585bd179202b42dd8bc10e3a029c0284015802a0a045e0813302462f0a056cbc9015a29a402840ad804202b4235800e815b2f240568a6900a102b601080ad05c6003a056cbc100420c340568021074a2f22056c5d10ce502ae5e085b9108d01be048806e814f0084171800e809f2f2400783a5028a0ecc0314015979200543f1805080432f2c0558961009e2f042008a23014e2f2c0558b91009e2f042dd800f07460082053c56d14a228f2027c0a7009e01440078bc906d202ec3d6830b032e2f0a055c00f1792110c5e5889100a200540068bc10802037a053cbcb0ea620042be886f14a2293c14a8876806b03fc80d815b0a162a2c01a407f972e00942fa4035812202345e080fd0fca03d40d7803480eb2f241df84e080e72e5406c407184ba24d2031ca13179500de4e783ea805300dc45e8bc3006e069c0538bc9015e1b340148075094e02ac0318835074a12340928073071a0a1407d837500e20c6c18c8771048e0e5c13586bf01e2040c44b83c50c86030c256887510d6218c47285ad0eba088405680810a820b4c111847f0dfd01c65e480af00ea02ac039838d06ea00dc0538bc301f60a141d281250052069c2468071106a129c3ff86cd0f5a231409c8a110d320dcc12e810112e60f144e8801301e20ca40b9875d0442111c341808100fe15040ba822308fe1a12039cbc900ea029c5e18037074a049401481a7091a20d425380af1782039c18e831b063201cc3b88aeb065a034c2208a23112e02da069c0710d9a20ac52382cf034e02bc06983070df227e45058a0516f22d8c5b98491112e2ad4249828709ed039e0538bc300e220d43668bc11056291c1678037034e231425585f302c502de35f891a80c72f2403a8071014e1b345e18037034e02bc54183a50f86018c4a4817302e220141698bc1118a20ac523813d029d02ae5e4802911922f0a03acbc9014e00dc01480ab178601c43438bc1050a069c1d2848d106a1ffc36680af01ce02dc517809b01f60d6c18d831906ce1dc40c58247085e049c03a84ad115e1afa05bc68717820a145e483a5034e1d0441a84950a6e0b3c4448ae90ffe1b3405b88cb1362282c50283b716c62dcc1ab88bb01f1039e50f850f011a039a055c8c9178500a603880a70d9a00dc5e480af0ea600940a3883501562d1c4a681eb074a2dac4b9801317820e341ba88a901e22b445438029172e1d9c28b865305da299449140138d9a20ac00940ab815e0db405587d913a9051e0e48037014e00943a98193106a144c0d98149106a0c340e480af0d4a1cdc4528a2f028d05265a3894d0aea1a243af8ae9111224c44cd85370699049e4b98bc9015e0f9c54380f1078a24c41ba8a2f0d5216d445d8af080c72f240a2817302e20b5201bc0a717961d4c01b8a0910dd00de01b80a717961d4c5e180af00e21b34093838d129a0c8c52f801509d21fac3fc8a0f106a21bc03188a90e5a0b1c2a0852f0cb2251417641279796029c057807117822534031cbcb168e1b344158a470ba21d4c3188b6b10de0bb429c82c70e520b3c37c895d145e15ec4b84037979600dc5a380a70ea601c44a68b6b10de15940d283ab0ff21fdc3878ae9168e20d4426851312620bb201bcbc3179202bc44486871782018c093826702c211140d185830362063401b842c824f2f245e180a70d0e02bc41a8bcb03922f044448b6b15d206344ed83c30d8206ac093855e806f10fc01b414791122dac57489db0786033a09ccbcb1792129c0d380af01620e940218493024a207c5ea4125824a2f22053c0a7179604e432d414583322f2209ccbc31792029c5e5817302e20b4c24c80b0814f2f0c05780a704c2093a053cbc30da225345b581c904f201c40538bc0824f05c40b980af0d2d04860a981c903260c8208dc32f040e28e2073c94913f20a8c05b40c392920f4c2768b530d262b5c45c80c30d1e039c16740f18a461cb435180e68187024c0478ad701e22f245e583a5034e0aac06140f189da27e4439841503ba18ca073c52314d5034e37c8b7908a60cda05bc1450789029e574813d1475022628a812080e32f0c3c38bc8803f)))) (q (q (ReplayFast.packedGroup 6 0x2401883a5007901361d88a42808b10e435386a1052a0b3c267857303661e6c37d875a807b124454384ad01c100ce1428bc28063002401883ab150e20a44ee8130806300243178bc90ad6208c3a1881080430054000800d02aa008400c40259792005418c831b0ee2066c0188001001a009400c80150012008454e403192da2f0a012c001002a00240cd8155153a03da00ac001001a005444d801911ae003a00ac19b01760054340828517850056019801500022f2401889c71292009402280bb127a066c0048941102218bc01e40338002003c3688144802b000405d893d0006002421c80150d961a3c37186e1139200ca00ac00100622f243f189c7004a002402280bb0336005404887570d0206bc5944015800200945e4804d0062271c22386ad129200540048949008a296c0c2403d807a2d0c4814031809a00044a48025008a02ec49e800900a600c454e86cd0c5e015c5678ad500b629741d58a5b09fe035c4818a65044d016e0268031000200244a48025008a2a743178057088e1ab400a40578d9a00040048a9d004a2f2405d893d033603845658b430079014e5348bc8809b0004006801911ae003a012c0011792003c00682e3003205ac0dc400197862f24026847d013a157c24c819b02c202c453980a102e609cc3688001075a00a413c81eb09720094026819b0176144c04d814d023206cc1e1858b097e26dc3808b290fd61f5453286d910a6074c50b884a809b0c6418d804d0ee22f22026c55f1785012e31e8bc28007000c0a2800e809302f43ab4031979220c45e1400380062f24006817102e605ac16980190062226c0228bc902e205cc169800d02d60064018889b13d6000c0b086d10012012405d819b001202443ab8681035e2ca2024c049148a2d0c4058131088e1ab400a4049979200340cd817102e60b4c0b580190062226c4f5800302821b44004862f007a242448384de808b0234026403d9206014c25685911102041424240319792002400680030da205c40b982d302d600645e08031007a24f45a1894d035a00ea01ecbc902e205cc169819b004500ee4768909120e137c0b6850080632f240b8817305a602fc269803116f22dac0f34031801a2f240b58bc1003200c401d851f11da00f2018c00d179205840b5801902e602fc26988a502e216f4169835f145e047400486d1178600c45e0851f11da00f2018c031148a256201dcbc902c216f45e08a0f0c6e00340b580190012066c0b8817305a602fc26986d1178600c45228022806300245e48031012e041c52081308063002423e856a80072f24006819b0012003c18682d706d212740c1804502e205cc0b5801905c62f0401d88a50b7a02fc3db8235047e0d7c26980310c520abc1538049145e222c08e878d11c62acc31784eb000610140da808100ae1d2a01dc00f17920034022816b00320b8c5e0816102e61b440b88009061a060c24e836903360b5c140836106ba277c4f889eb023a00ec025808102ce2f0c0d8820b0c520a9c470888b05d21c043c68a411566132c0fd80030a3e04b4084404b823a2f0419384050c9213ac0988107088e10da01dc11d178200245e483b109a623840b3808103e21014325864909d604c401d8acf15aa2b9c10f4045801e0da40068bc903360b5c186804b077a0efc3db828106c227ac0378019087a0114045828b02260e442f387b9010212ca022c00f1792012c1de83bf0f6e0a044ef830d13d601bc006801913ca00240c1819b05ae2f04444800f17920a041d8819b0012179c36080b91786020447888a10506059c40a84d300b6011431783f5071e1d2c34e884880df003c5e4804b077a0efc3db828113d627944f883b100120c340c1819b05ae0b8c5e0811d0e36281c470862f036e2bfc01d81070286113446c81310d1e1c4c121405b811e01ba025c7c3001d00be18c82ad000200a424c819b13d627944f889ef015e09840258b6b0b5a004c04b88ab00e61b341e681eb0e7e0644570821f0f761af4017404b97820e34501805b02ba012c01c8bc2814f066c057831f0cba01d640f828680b30b14025815c80af016402b81e080a307ac3668212809f392c0d080a50c821db47058df70aa627640954009801a0022010c00f00ea0082026c94913f60034004802d81260254029402397920e9416140219792003c44a802c802b00340048ae900760b3c44489fb0f3a014c2678ab1138221c42ce85730d4e23b43d040119522003a006c011001a00542de8bc9004200340288bc9074a172c0074021833e05ac028401f85da118a008c00d002a16f45e48bc10b7201440b5819508ce2f0a006c011002a16f45e4800f003e0034116830b0ee2110c2ec40119792003c00f804f002200840cb8bc2804300542df80211796170c176800f0576007c2de8b6b11120634116831105c218d45578ae90f1a01341a485370045013e0108bcb16d600542de8bc9001e2f042dc8a2d019603ac31386251786063c3588ae9056e008a010c0150b7a007c140800e802b2f240078021014e007c5e4800f001a013c0d480211792003c5e08443073a11745748015150a04f2053c45d00a1013e010801f001e04d45e140219792003c027801f1792003c0068021035200845e584a9001e0aec5e4805d009a0052027c05102d605140ca40218952003c15d801f1792) (q (ReplayFast.packedGroup 6 0x1cb436680290faa214c4a08bc31306063c230884a80431b34139802904c21ca401081af0faa214c5e1812d031e212c22581d909c603140f687aa8043025c594401396d629a4366894d145e0e345e080070a7220ac37280038006004a00bc6cd000200444a6801d0aca2cfc563801f002a09cc124802906e201b42218a2f16d613bc1d582a10c2a04a43ca8171048a090403b8017004213a45e086e5027a004a010cb6b0d9a22240b785590d8226dc0408b290e7e29945e08bc3040e074c49f813f042100760c9801c803f0004020401d8fe223d200ac041001100465cb8bc90fee1fac5748027005e02bc0088a15129a00c411382cf02de28bc1ad40118fee1fac5e48027002200bc3fb87eb015e2f240138ae9129a00c411382cf031a05ba008cbc9002200543c38bc2802300743fc8513129a2ba45cb87f70fd6003411380af0022025443f802b00da01a43fb87eb012a2dac40482cf0ef224044d680e301d100463f58ae90fee089c64287f90a2625340c981b70042007c0088afd145e00944bc816e80232e5c4a68bc109ce1fac57487f7044e06dc3fc8513190a004400f403197921e1c5e1402f8fd61fdc5e4802715d2003c4a6802e804f2ba4426816b17861e1c0c780090156009c024402f802a2e5c5e487f70fd602bc0368a2f11122abc22182cf007e05ac113402b90fe2ba4517834d0a7e2f045b582b4804303cc2d1401f8002045c1768b6b08c5004657e8b39095a1fac00e8ae90fee089c0db800d015e064c3fc85131726321416780b503661a9c5e1801100a100765e487f70fd629a400e8093012e2ca200ecb97002a2f2400e80071782236c50a838d00360924023894d0ff22e345c98c85003e1cb4397802b095a2ce457e83eb005e098401480050bc215fc0108bc2805f12f40db80b500222f0a015cb9704922f244a6801d000e2f04023801511b6285400f872d071a2e345c9802b0ff23214000811705da2dac231402b836e21ac45f810d006d00461308029031e00440c7826100520204077815f09e2031443181d9006606ca008c30702f205ec0d982fb025a027c0ec80110b3100860c788f6803f2f245348015003a001c5cb8bc111b60e3412487f70fd60b1c2a080d102b900763fc8512802b007400440078002001c2e487f90fe21c42003c94d16d620ac3668a69148e000400f8031129a2dac53486cd105604f439482c7000e07ac24f81610085001e53486cd027a2dac00a849f02c200ac4a68b6b00021b3409e801508c62cfc59c882b0e520b1c57086a1006200bc4da897f0ffa15a433f8137000e185c1848020805712ac3dd83cd04b1007e167801309560f340158587003e2e3403540438d9a04f457086a11056287430e890d094600bc4dc8087026e15a2015c94d16d61b3441582cf002612ac1e68587005608aa00fc031129a2dac00087290e561cbc25e8709002612ac50e83cd17ae161c59c801e807b07ac004824914d21b3441580010b9e14e42e6863901521ca4395872f0e122dac1678031143a28bc00984a317ae209c1ba8b3908c6042c54681d4803b0004020401b803a006c5e080a300b100ce09682fa80632dac573811e805f26dc03e887b043d00b65cb84a10132064c035402782b2097c12b4025859e03240db40199fea0192006c00d003100060008bc8804700045e440218c0a06ca00ac2ed152624ca001c729058d000600180011782023404782e702d9000e0008003015e0084011831b06321dc45e0865b063a0054322853f00ba0adc4ae402380022f04343800303360e941398bc3094e010c01283a5000600a40cd8bc30086129c36d84bb00c602bc4a68b7900022f04010801504e612642dc802700022f042dc8bc3005a000c014819b074a1b6c25d84990086129c03180af129a2de4010801504e628bc1c38a75004601e406680d500ce0d643b8802f00fd00b61d280030336010c2538273015e12d4336807100e9009e1b082db06ce035408880790045009609280a680472f5438184550f2a04a4470873e8043000c057826102d6012a00ac1af10560c7a008c21d1785000e00180bf0b7a09240cd8bc9001e00045e08023140e25a400881af102a094c15887708023000c0608bc9017e134c2de8249004225345b58015001a004400c819b001200045e08a0712d206bc41c8821102a204c12981710ee20b4c16482cb0f1a2c4c2514023804a2f240108b6b002a003400880190012003c0118027012e15aa013c1b7020e28e2012c0011782000c2de8a2d0239000e010894d00122d0c5b580011782000c049808d0c8e163c2bc89bb0d2a28fc4b840038006002421c801103362f240008bc1004e02ac44980250da21b2c20c8114804f00240108b6b002a18bc01188890f19009606d8a468047003400880190746003a010cbc9004605c401040238042066c5e4817305a6008a010c145001d00560018009001a00045e08439149213e40d98595057a0ff42798c9f148a222451683c7119e0474202801503fe192c3b987bb134e0f54181846f059e2a5c3808abd178608743e74015833a1dba000c001001a005400c88d7001d00560008bc9002a0c6418d8771017600841cc8025063a0c34001800903360504019824b004e00b4022804d017600040cd801517920c6418d8771004a0084019824b004e05041cc831d061a) (ReplayFast.packedGroup 4 0x104385819d001e28b40058bc0801f024404787b5113e21e422c800d09ea05b4476859e801725b45e140078012008c3da87c7001e001c0058a2f145a287c5e084e7141e0da4481400b800e0b3c01188890015001e5e4800f0012008c0018ab30886195c2ec80068027020c04284f30a7601ec347803b0f3500060008bca80231c245e5400b82762f2a003c291179500161828bca800729145e540019792000c000802c80070004008894d003a159400f8fa50492005400b80031ef6017c5b585450d0e3d942778d7f07561c3c5e18ff51e4a105c78881a10052392c05285dd1bee03743b685e30bd229b428a855300020dec3c38e0b009e27642f587db0d6e1efc00c80551f061bd401586fc800709240008015112e29a43668011129a00745638b6b09de0eac504801306b6000c00f808d005e2f0c0c788b7000200541248011003a2dac27783ab00260cd47b280171e2200a47258a691c16002c1188a091bee07f4584876d0bc6253433285451ef6225c366801f1fea09cc7d28553178235fc01a8285009e276426087db14da00144dd80e5153608540ab89aa800b401c04487bf0d6e00ac45340039786001400385391056000a002c029031e1994366827304c2006c01c8021000a06dc0128026805f253401e8006805721744c58e60804b))) (q (ReplayFast.packedGroup 3 0x4e0d9859f121229dc3de400f801e2f040058bc90012008c003816b001a2ba436887b50f8e28bc50f891709ce018426f8a0f1205003e005800900462f24003816b15d2003436887b50e160b7c0018889145a2c2c009803b027a1ae4317843901da23a4392400b8012008c5e4800702d62ba400686d102c21c2c0ce808d109a1ecc3ab81af025e1a042de800b004600245e4800702d61b440b0875715d22134385819d035e02ec340400b978228b432480130076152c0b240078012008c385819d0082002c003851f0122023c00480230e1606740208bc10a6a192400785bd04e2210426b400f800e2f0429a80090046) (q (ReplayFast.packedGroup 2 0x6bc5748a2d00460012000c023000100163da8a47027a0042001c0091112008c385800f0006003c00580231792001c0b58ae90da21ed416f88890a7a137c53e4003800603b40024003801600240118bc9000e05ac574800d0da21ed416f8013001600240118ae90e161ed416f8003111204bc5558ab30995) (ReplayFast.packedGroup 0 0x45e18003015e063c130848704f209341288bc10da2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000a0a0000040a0002000000004000020084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000a0a0000040a0002000000004000020084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000a0a0000040a0002000000004000020084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 101, 122, 157, 173, 175, 182, 205, 207, 213, 215, 231, 234] 0x48000a0a0000040a0002000000004000020084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
