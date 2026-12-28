import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2b4558a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc5588f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2dc59897) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x102139) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c31847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac3182b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21642b819) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ca334628c3)) (.fork (leaf 0x105163) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642b855) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xee1bc33847) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631461883)) (.fork (leaf 0xd619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x108139) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x10e1bd)) (.fork (leaf 0xfa1742a84d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43a859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c45682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b61742d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e851) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f636c6989b)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x103163) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c63857)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11620c05803)) (.fork (leaf 0x15a2ac5288d) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x10d1b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1742681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2944a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x72064)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20238440861)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x105139) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0x128820))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1de39c678c7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc54839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xc21742681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xba16c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b435863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8b1)) (.fork (leaf 0x10aa13) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21842c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f87d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c1081f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822e45b899)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1622b45282d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c237c6789f)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746a89d)) (.fork (leaf 0x10d18f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b616c2981b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c43786d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1a233c668cb)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xb215c2a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba1542681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b2354698c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233464851)) (.fork (leaf 0xf21d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10114b) (leaf 0x6704e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3182b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba15426845)) (.fork (leaf 0x1622b448831) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x202384688a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b52232c1eb0511115e1448b97050510e6209840f043d10d64858bf3121d10c659a8bfd158910be48c8915044110a659788df154a241a1fec4730a8214521f9c99107e50fee4e689c716810fde1e183c504350fd60e4896d07e7265411043f1863a086a1f4c77f17c21de21f3cadd159a14721f2c5430a290f8e4478a5b14590f5628a83d3877e0ef410d43d1921a2cba0e4cb3112d207244b643cf876a0ecc10d43cd870a0e2c10f43cb9fc23fc216dc2db1c590f2616d8e2a87770b6c71443b185b6389a1d6c2db1c4909461288d40873b094469f439984a234f21cac2511a750e4e1288d3884f309e4699438384f234c21b7c2791a5d0d8e13c8d2c86c309e4695427b84f634521a3c27b1a250d1613d8d10867709ec687432f84f63432196c00b1a090cae1608cac86530b046554327858232a2187c2c1194d0c3613b8c8a85330a6463d430b853231e2154c2a918d90b0e1548c6a84bb3174161825d189d0c261618c4a860f2c8c455409d96420272041cb1d0105013e590804e860b224c59942f3914e2922178c3bb04350b9637a877c85c71ad435b8b4085c32ccc4468a5b145d018e031821a85bf38fc72082dd91520c1459742db9c42000471142d780e601aa01ec34f007a0d5a16acaa514a50ade6418c850103184c0408b3084f7342411c8d0a84f3349c3808d2884bf345c5bf8d1884a7350c6a2818a84a334d411f8d36849b33d46798cc716f103fe66e80fe8017002c6778cdd049e002c15f82c119de093464e8cad197e002c160827719de09346788cd519ae331c65d8cab05aa326a127ccb116ea32ca126ccdd19262da464a400b85ae09441608caf057e328415b8c910532320413d824f04a6097c13c824d00163fbc7f68c108017002c60f424d849a30b213cc279186d097e12f8c4484a7094c62a424f849e319213dc27b18e5094616082bf04ee0a641548cc3198a32cc6568c9d193e32546468c7b18da0b6c12e8251189a313c6248c3d023630ea16dcc5d18b21a2a16bc2c1057e09dc66c8cdb198e0b4c65f8cad193e0b566458c8316c23212169ccc719622dc465942c3858630e41118c3a8587094461e42c1994608ec65242bf84ee0adc6474277857e0b0413b825d04a2317c6308c59189a313c6248c3d023230ea160c2a918dd0afe14c8c7c856f0adc154827b18e10ade14c8c7e8553319c0018c68853331d41188c7684f7093c13b8c62849f094c1278c5284a7097c1298c4284bf09e412f8c3484f309e413d8fed1fd6303a13dc00b183909e61268c2a84ef093c12e8c50849f094c1278c4084a7097c1298c3284bf097c13b8feb1fd2303213bc00b1835097e1268c2884bb093c1288c3e849f094c1278c3084a7094c12e8fe91fce302a12ec00b1831094e1268c2684a3093c617825104a63f947f18c0684a7002c60a4251849a308a127c24f04a23f9c7f28c0884a3002c60b424f984a09365908c2080172c74609400980122efc005424b80122ef4005424980122eec005424780122ee4005424580122ecc005400780122e740054005800a2d44003423f800a2d3c003423b800a2d340034003800a2d2c003400180022d24001423980022d1c001423180022d14001422380022d0c001422196462c7c59e421f96422c7459d421d963e2c8c59c421b963a2c8459b421980162c64004421795ea002a10acaf30015084e55c800a84232adc005420f956a002a104c9fd0015081e45f800683e722e400341c9916e001a0dec8b5000d06a64598006833f22c4003419d915e001a0cbc87b000505ee43c800282f321cc001417790d6002a0bac715000d05ce389800682e31c4400341678e1e001a0b2c70b000d058e384800682bb1c1c003415b8e0a001a0aac703000d052e31d8006829318e400341478c6a001a0a2c633000d050e3188006828318bc003413f8c5a001a09ec62b000d04ee3148006827317ec00141378be6000a09ac5eb000d04ce2f48006825b179c003412b8bca001a093c5e3000d04962f080068247177c00341218bba001a08fc5db000d04762ec80068237167c00141198b3a000a08bc0070b36001208ac0070b320012089c0070b2e0012088c0070b2a0012087c0070b260012084c0070b220012083c0030b1e0002081c0030b1a000207ec0030b16000207dc0030b12000207bc0030b0e000207ac0030b0a0002079c0090b02002a078c0090afe002a077c0090afa002a076c0090af6002a072c5770011038e2ba800881a715cc00440c78ae2002205ac54d001102ce27d8008816313e400440af89ee0022056c46f001102ae236800881530c3c00240a7861a0012052c2e50001028e170800081370b7c000409985ae0022048c2d50011022e0bd800480ff05e4002406982ee0012033c1750009018e0a4800080c3050c000405f8166001202ec0af0009016e056800480b302a40024057814e001202ac0a30009014e0348000809b019c000404b80c60012022c061000900f602f8004806f0174002403580b20012017c055000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa1228fc1b116fa06ca28ccb350a3e2e5c28c451d8a3a2cd228ac51516691ba628f8b348db7001c43843d787ae2cc236bc00110f91b565168b328da70014460456f920e2cba125c24b0add18f611d863c8da325ac598416d8e022c840b6409d8c4e0272173c00105cd1b3e4b68b308d9b09145004435886a2cba365c911165d1b264858b2e8d8f08e40a643d987b22cc21edc3db16610f7e1ef8b3088e3091423843dd87ba2cc2362c23f0e2d1b0e118806a8d83088c0164311800a0c4227ec24709f9019600180648d7f08e436a42d9800e0b621bcc379165d1af65178b328d7728c4599468794662cca1c0c381165d17f61bb8b2e8af32b1459a451794522cca22bc51716690d161428b2c850f0a1c596432788ae2cb2154c2310bf900260048578817f0d1405f8cfd19e633d4356424f9962198465940bf8d0e0c9c66e824f064e337434380bf0552333c65a830f0c2e0adc18582c30c720c246238b551891093e6638ccd049e0aa205fccb1017e32ca067c0cf0196086a041c08101051ae66bb878b1af10f8621c83e08d6f1e0c17246b587d20e843c382208d67268c4d58b408c7318e462d4327864e339a296c52d1f711a262968fb68d0f0c9c67442b7856e321a30bc617192d1a0e27084d3167d1a067ca8aa91f2d0e36749838d1d2919d66e488031b9519c677289971dcd19be6e488091b9519b63cc81e30442001410f466b9c0e218c70246699bae37246e58b9a8ccf3a4c48d8e948ccb26945a0466386ae2d4c1a9465381a2157c1454651965e0c5422e84888c9b264c4c78b408c932cb40c48293050d18fe26e8181097d18ee392872b04391686596829b0ae90a06596829b05021436106820b04350e46312869686fb143459a432d8dfe1dd2194c1890ae90c360ac82a1035d0b4e2e785d105830df459742bf8e761cf410e427b8446168213cc7370e5e087213bc6f70ffa1fc212fc93f12760872128c411081a2cfa07fce9307223a52005c25f0c76094413c82991a4a09ec194830d001609dc15f82c11a0a33cc6838cb105a603fc6598cf5190a199a07fcc8b193e03fc6598cf5192a1a0a07fccad193632ac6608cd501fe33aa186c30d19760cb41268cd086530cb4126832919aa33b40058d068c77094c6a7425f9ac6358431d825f1aa518ee14c8d2107060e741a3c2531a990a661a3863b064e33b414c832919ad18ee681832719ce33746808cf516f633ca193c29919a6334416982a984ba32da14cc25d061a32f212ec3270c7618fc14c82a90c72097231fc2b7191118ee30b8c988c7331642e88c568c6f384c0038e148c6b39340028e4e8c67396c4728e5c8c633c7c2318f208c5f3e2c2668f8c8a5b2ccc7da852d1f6518b67e8824b1fa50cae7ec80091fb50ca61868cc10656185c15f8c9c861b0ca431682b7061918b630b8c9a84a7350c1298b2d0e7e3512315c07b1662273a314c6ff10aa1fd230bcc930c4e325230ace8d1d423a8c7498e951d0e2ea473e461380ea01aa301cb31074a0bac1ef460185f60c9417345ff911e25c22fdcb33037a067451445f98ffe1ff421745f7924e2d022facb2f120e24442e285f30442247c5a045f3923a248c11045f195322a3a2f7c6410b5216822f6c5d30bd718fc320821c8bd3231c54b8a8e88d311a410e41358ef20e8409a82208bcf2ccc5178bf1146117960a081490d31178e4b38b308bc3079459f43a18eea056c3bc439787420e5c10f45df90ba1be43ba403d899a00f22eec08f043d176e7728ee70a9226b459843b783c606b2178c3b705e117662968b328a37146c59a4489965e0f3410f80410911175e0c484c5036117565068a0f0439062e0c58729165905560aa81650eed14b6565852d1669174e34d813d0b771a9c11045b98982130c59f45b796c608aa2dac25502ae08b20f7c1ef00d516ce46b88dd043916b606080c30435169e23f847d0435167e597838108c51676598896d17e225ba09ec69b027a1a5a2cdc3cd06a116664b48b308b2f28ac59945958d8a1b1c5a0459394ba296452b8a5b04421afc3608b408b233dbc52f8f708b1f26a44d782208b1b2f5c4e2458b935226944d782210f262d022c4c22716ba08aa2c3cb2d057216160bf84568b071d340d98b8503591606465821c8aff1bec10e454d9432285c10e43c187820ee4322854c86f70dec597457d9afa364a12dcdc904b6372a2bdc6190fe515de4b88b308aeb0a045964573949a2fcc52845718dba1b522accf9f048e3e822a7cb950501153646289c48a933b9420a8ee6893f20dc24f4545874e146229ec3a70a3514e675b8ecc8a6f3cb41228f2e8a233efc288452f88e61452289cbad0a3909261248fc88a2309247e3450f94b2295c5a0446393f2118c597450d8a3e2e4c28a45098a121a72141cb2d05062e4413f4509978a1a7a27dc7fd0fed13e631f85fc89ef1b8c11044df8a5613460f8851a898f14ac28d44a995da12a225cc7850ef912be4ce8b4084933f0c1248fc4895b2b94254c6ff0fd9129634b8bd50d31128e3df87bd0439127e5968849093b07e414044978eea2f943bb44938cee2f5433a448f85062cb21fac3f5166109fe13f8b2c89132cbc1bf8ba306f50dfe1bf8b2e85130a2459644878a322cd2237c3190626086a1f8c32307e111b6596829503f20a12234c6fb0ee9119e11c86db0e4a) (ReplayFast.packedGroup 6 0x2cb414d858690571ffc110482785762cfa412cda71b79207e59785c715561b2240ec9f30c4a173c34b41678b2e059c343481b965a09fc5c2834482c705d40b187f4903316c4353867c8f4b2ccc54b8a030f49205e352861b0d39205659a81f9102714ac22b48119662224456d8598899f133c25f48078c22210433b48058e721682148cb2d05220ab419348038dfe189457687ec8f4b2ccc3c287a485df0c141778b308fe727244ea850e8fcf131401d834e8fcb08743e2827a8fbb1bdc3fa47db911e145a3e8cb350a860df23e5cb350a86137a3e4cac7166a17640f8851a8f8f186435286a28b5716ac13d47c58e621cb410e47c3830a086a3e0c4f90f0a16bc37547bf827a1a6c0998784826b15bc364819f02691ef630c88070fdd1ee60a9816982d21b1a3d9c15302fa1b1a391cb310c122b6c3d845718e4615c23d8cb3111221c1a3d7c60d0d4a19ea27dc6f709f51eb6110842f113a1b2a3d2cb330d0e1aec44687a38dca08820f9c6bb03e6165a3d0ca07141208723cfc6190ffe1e763fb8be30fe517fe50385fe8f0b296c52e82208eff074c3b8c0390a3d17fe44385fe8edf0bac173476d85fe0b9a3b5cb350a5607fc28d44df89be2cd23b4c1cf03a610e23b3c47b08f2086a3b2c1ad170606ba3b1c1cf03a6087a3afc0d108b610f20f7c09500e207ba386c2a102a606ba385c9d108a22cc20cbc19702f62922384cef31dea152476c8ebb1d891c1e59889cb0b311c167608eda8e073b0476a46f19d323aba16fc2df1d0519b67368e828c6739b4744430b861618ca31bc6370c6519ae6e78de48c73373c6f54635872636e2317cda31b7118b66d18dbe86c30d846c94047808e35ba30bcd571add17de0238d688adb355c6b4456b8ab21c3477645598a961c2c76b454b8a961c24761454b875a1c1c75843ad86c619ac74d436385be18d474242df85be0c2c1b183ad1c6d0b7e16f8e6e8617152c18587051bf9152e27887031bcd13c624286f11ba112161c986391b750e4e1c9862f1b490e4e1b0862d1b290d8616b83931afd0b5e02383611ad5094e1188013079e0b5a023c32f04a63562016c00f001a088c023846f005911ae3c881db0cd90b4658988ac859f0b4416740a188d60282042c46b010907a627881e880a313c402843838a961212139c54b04e505be2a5816e813f152c04f42c78ada0b1a138c56b04e1097612e83828587097467182c30c2e33ea197c25d065e17dc672452d8ab214b2387c70f0a591d767b68f7c8eb73db47bd47599ed63dea3abcf491eb91d567a48f5a8ea73c2c1dd474d9dc63be23a4cee11df11d167718ef68e7f3b8477b473d9d6e3b3a39aceb91d991ca67478ea48e4f3a4475247259d223a9a390c3991cf10b6e6f882da8e3b37cc16d471b9b8e376a38ccdc51bb51c5e6e38ddc8e2b366c6d747139b3a36c2005c00b1b150e760058d888707338c197425d8706097465c4383996a333a195cfcb06550d1e7e58fce817f02fc6b94309817e35c2005c0bf001635d214cc3091ab502fe3898347073a0e0c05f82991a451c4e1848d5e8e230c246ae432b9f9a0caa124cfc1049114b67d7852c8d133eac34445599f121562387cf870ab10f267c283c88c633e0c1e443bb9e3a0eea1d8cf1b076114de78c85370c623c9a29bc5371e691c36769870b9d7e1c2675687079d2e19ae740863585be39aa1ccce3d07310e5671d839486df38e41b746339c6a0d8a16fc3ad0c6618d471982df1c8518d631a8e508c6718cc72f42db9c060b6a19dce0106750c3e6ff830e8c6f37ec18543ad8e0a0eb431b8df90cd6382231bc6371c2d1c166f187039b9a1bc66db86399b4218be6c8862d9af60e4e6b3836184a63552197ccf90585094e30b825307260d8468d8cf7065d094e1298d468c2f33842fbccb519950ade62482b68797311c15b432b87960cac3168fd686570cac7ef43cb879617dc3168fd48bef0cac7ee45598ab23e743178f928ab315647d343c987923e6c3178f90879315647d243bb877618c479543bb8a6e3ce21d8c3b10c623ca21d8c5371e6d0e661cc83b105be392a1d8c6351cb10e663198e66872b0e541cc82df1c910e6631a8e56872b18cc732436f86de0e5416f8e46872b18d472a436f8c66398a1b1c36306de0b7c722436f8c6a394a1b1c6331cc10b6e16d83630cd638421b1c6371c3d0cee1e4833b0cd6383a19dc6371c390c3e1dd830f0cd63832187c6371c350c2e1d8830b0cd6382a185c6371c310c261848399017e347c1b7430984a6352a161c2c3072a0d8c19d8d1c8587094c6a442b7861e185c15b830b05860c2431c45f59e223c3c2fa8f0f08a23c422fac9d1166117ce3fd8b2f0ffe20043fe85f5113a08842e2890b0be617da2cdc1a3034a022c2cd458b935a162a1eacb350a7e0f52332cb350a860f52300cee51dce176c33245ff80022354451887c8bdf2cc44d085fe80d708c4038806a8b6f0004300425584aa055c2db85b48b2b088c2f743b780720eda2b8c2390ae1164e118809500d507be11881ee89f3295c52c85950b250ea61188073075201aa0a6c239031e05a40a64301846213e216ac2ff05f60c0416a8b2e858b218c1624465965a0a5423243fd87fa2cd2377ccf519e61ab2309c0c90462024c1d481f70c251bb62048b6708051bae33c8bcd0cfd0a165968575170e))) (q (ReplayFast.packedGroup 6 0x2ec663832e85e72a94179480f8c9618143d4880e93ff060c0c3821a93fb1b9c54c859693f73b9444089f98152087a4fac22500b608aa4f5cdb30cea278e6de8dd29067254441946158c2a241a462c8c51661251e2958520901f251c31182a88cdf37246e5866f101e2d024f0c3b305d60c4c459432383360034191803113ad19a66ec86691b6636f213fc28716de09fa4efca0513bb1e1452849d9965e0b045d0837a93af086c2d686c093ab17e443582208373054c0dc49d1853606c20f0c353173e0d420eec1dd03c22cfa05cc0b70172086a225c44b167d27364a88f5693930c0c37649b9830a260a4d9c2ed043d26b65cf83da93571834110470780fa02043834169832205a24d0c1590a2d267e16e86ec933b181c443821c933710145d0840293272cc41ef8b5f07b121ce452887293032604599498f94a62f84526498796662b1c5028980930713144bb49818daa2f6c343497d935e1e144bcc003083a087a4bbc03b035d25d645286d692e3054c150822492df218c3fa41b382b206ca4b6cb3112d70f6c1ef807505d6086a4b4cb35040a0f920f1cd771af2076c0f1821e8b771a942dd4069835e01a40d849678d362f3c34f4963844a01fc11449618b9e1a6a489c15102c21b1a17fc3a505fe1dba323c6470cf523ce0198187035d230e59a88f308fe230c2d348f3966a14ac28e86e903fa0f3a461c3cf0ed522b629583d6905f08fc110475d9662230c368468196661a047b4875d122620ba2fac6810bea23cc7518eb51d3a22b2384c6810bea23cc384495d8d0220ba3a9c5f50ea514de2fa85368e230f2c3884637907618da1b7c83b06dd13c61e582b709e237aa1cac83b07291c8641d872086130f2c184429987960a62023c2b70796011a05fc3cb017d152e15b883b0796152c76a4363879620ec15b836286170adc41d83cb06150b7e15b83cb10760b7a31ac3cb056e18d2242c3cb056e12122acc2b710760f2c2ac43ad856e0f2c41d83ad1d5d17de15b83cb0bed256e15b83cb09e237921b0c3cb056e0d8216bc3cb056e0b5a197c3cb056e0cba126c3cb056e09321c9c3cb056e0e4c6df471580161c52389c00b0e251c3e340870e8a5b1a0429643c98d020f22318c6810c611d5e47987568eab23cc3aa43b18bea0ec21ddc5f51e1a0eea4a9c8f31e8925464798f4682d705ac3634037835e00dc0da4193831e064c10d4641965a0a1c5bb82888b57190439b85aa929b06640cd821a92972a4454a8b408ba704442e185d29287118c4f789ed165e0c0c1ff493984421e1444e8a4e92632364597492f921611c459f492d853606240d7457995ca2b1c2bc48c5939e2312494cb2f0b9e2ab42b7441f9b9209b46e544198832107c59f432186360c8410d4927965a0a5414244d1966a150c268492595ca1bfc3fa492399ea1ab4679491f940a1e1435d491d910e28d248dcb2d032a24561588286922716447bb4911911e0882487cb2d056602ec1a2490d8e1611144e2490b870e0e2459f4909879a0bdc1c045a58b7a169413d4907965e0e347504903871a3a722c5c7ef17d61fb212ec8570f6e09722b4c0c5052a157c14245618ac215a459a8b0716590846108858a91f7118c4f785fc91ef0b742cf439d910e165a005c3cb073a002c6b2888480170c2400548f39e76286c79e43cb9a2e056468c42b7879600fc15b48f18cb2187c15448ed831223ae26b84be91d32cbc4f788be91bf1ae46a94587965a02ec2c3440f843a09e432e85c904f50be617c840f0dd922be4578a5091af01244f78b2e919b0c0c22c84089197196432e821c88cf08742a686fd08cd046e08d81190d2d047e34e811f0d2d212e59a8ae7109504ae353812b0cf9206635385b1103223265e58678918f1aa43558b40860b2cc418288c58c221662461cbcd0aed230611085c50ba522fe5978aab0b9e09e409a48bd8d4a186434e48bb89b212fa180c61f060122e64538a54916f2cb40ca82b9050522d65978aab0b9e15ba459c2fd05cd114622889df166122c601986c082bb1894252408982ba1dda036c08900d922be0de8a488bcb1ac43578b40827704ec2f248ad9d661c267658edd0e1115e6502857890732cb415888388f071e0c110487f90fe1b5a09dc14302761a62455c61f04f122a61fc8ed08bf337244058dca8af73b6477742c3885e17e42bd425d8c3e1fb2126c25d049a0b0a44dc0790ec5224e19a8337035d222e74e88899ce23a1a442cd7703aa35e2440cee508463b9a43ec6f514a205cc3be487b9ea63d8a43cc80d0441200619686ff100121de6bb87991af11bbe6cf8da683470a646b68d811b0635dc2b681a30dde0f2c12e48758de61df40b887f690e70b7420448718de61fd40b8877c90df04fc110486d8572123a435cdc9101a372a2c7cee50b1e3b9a434c14102761b3a433c7f70296051436748658aee051c2cc420391222a5c0b342018402080c10d485b83ea07dc10d4853965a0a6c0bf848e909b35dc3c88d78909730142bc48358dfe2a9c196880182421df2384c74d0e121d4c7838755076220d23fdc7fb10012126050809c8bcb179436747dd8ffa1f72400c8011681211e76488439dba3bca036c06d0d8520ee71782ef1c6120e60ca827e906f2a9c19648358eb23d1c41788339eae20c67b38f76905f1c3c31882490d120d1c288832a8b0f) (q (ReplayFast.packedGroup 6 0x62414d80bb0aba0a2a5bbc1a9040e263a5bac24f19ba248c16b432f849e0cba594cda91b7a2ca229ec5430a792dc64a98e8a96df150c1d3852b090e2edc26f4b6d84362da604a83fe96cf2ccc54b868696cb1bfc55388ae84c70f34131890a8da32cc42f18bfb0da10cbe197892296c72cc44e5857696c3278422c8b3896bf020403e86d096bb2fe4547499d96621d744ce859c96b32a9c5018a8e8e77157c55e46bf8e761afa5aaca4f17ea29425a9c1590b2d200e42e880286532cb41498b2d03f20ca25a8c67d0cf628a401f82a5035d2b0621f8ac0969f1c04573482f883a26a441743979d260e5c74a4b4d861e374c6f444779d2611dc74a4b4b965a07e42af871a96930ffc5d5840095f305cc3bb483b80d2244c019821a8ad71e4c36d433b939e0cea29bc6ff14a90f2e0f58640867718444b942b792a214dc1e5883b056e15ac782430f92a20c3a16dc9510e2e370c16d8dd70e4237b4394833b0a72254c39f8e8b073e3a843ac8eb515f2257231bc9510c6d2d1e4a8833a8e3b254438e4b4592a20b6a1b1c95106c50b7e4a882de875b25441d64b439662087c21c82ed07b920be417821e967b113c598489b87be0f6c176889a96772cbc4f781348a4f2cb40fc82950e35092e293824a90732cb42ae88388757217437f86190b15014e1d5894116610136026805307fd0166204805907fd2ce622083a3087920ce59784350b8e1eb239ace711d1a18543928eb50e6a3b2439f8edd073e3bcc3ac8a931066257230ace8d0c2929ae08380fd0b9e2b9a507ca0f14d525be0ff83bf012601aa338c6711da11bbe6eb86690cea1bba247c48f0a9e25ba48dc6f50f1a1df241ccb2d12362dbc41c4b378b9e21641d04b2b9d2624ac74a4b2984b6374a40ec81d10b92c9e294824a949729245ff8a4a8ff3217437f87f8935726ac5984b25800a088244bc2991ada36046cb8da90afa225c3ab856c96470a944318286935726ac1fa4ac38b92261a4c8cb3113222b0a590c785113e294a58fc29313e9225e59680bb112d2c7639c8b2d0e360a4a160cb2f07022d641604897965a0acc23642d185a2225a58dc86310aa11b258cc6f90d7d2c5e4888bc10f5d2c565828b3492a337dc1528df4817f254405f8b131ad902fe05f8d84962735dc6bc8b8d1ac92c467558ea9075625045984b0f96661b9c44885178a2e2ffc2cb47db96662b6c3ff87fd0f0a1f6c1104b0394ba2cc43c2860d07e92bfe01a802f036d0a0e431828310ad2bee312811e8cb72cd41e78812817302e412946578cae196c10e42a98c0e0aa257ccec91eee3b747b38af79de62a4c4e64af59aa6185c6c08d83110a35942b6454f965a153c2474af395de14fc52448839106097c36b4ae784f21dd256ec5cf130d266659682950b5a15d2257c999095d2b4655387830e3e1e023efcaa7092d1f663ef87d8959b1bfc5538a48957f00fc13d47d98dee1f6455f4acb80fa0892562c3ab127a2cc2561c88f0eb9165607d85949583110c59f4abf8b761a8255ecb2d052a03142ba498790ba0cb2488c60d0d4a19f2402cb33158e1e1440289870dc624420aec9f302b929de59680d1116d165631d859494db37241348dca94cb14c4125471b965a15d45b982868e2f1c6c38b8dc91b9637045cd8db2949b15742d385148f7b07e414542178b2e085c35e475799ba093c1264755947a143c3c28a3f0f790eee1dd875686df0eec3aa430f861e0dba184c3091b09254605f8d868eaf25443ab43998a6e3bac7824395872a20ec1cc8e7a943f0e5473b4953872a39d229bc53712a50ec678483b093c3035453b47978a922cc42c787970f2618023d6c7ad165d0dde2b98b2f14a2293455882dd06ed24de0878a6c923f175449b48b3802a22ca469c103143d08460b98210900b247c59941a3849e0f2c0d147b9820629922e9c10f0ba515e62bc8b348b571ccc402417d82fa1ee21f1c3e31665094e006825288eb234c2d54467820e119a18ec47913c10bfe18e847505fd11de4908397125620ba13fc27f165905a623b81688bff24ec2ff4abb8ac6176455e851a912b0bbc58f88948c2f1c4430b4ab990c6215c1934ab7803e006421c4ab58a1e13e441e867a9567238c470821c955f02c459f4aa9824a088254fcb350b4e115a54dcb350aba115a32ac5a705cd16364e2858d091e1952549cf0707612a362e787749507286c50a845694db29b459946c180921b0253ec4cb049524de10e82790df21e9c53548b38ece22ca425cb35126e2b343d5884a94ef035c10d4a6d8f0a1b9436a4a6b8dbe1afa2d5c5c90b5529a652d889f1499299e457822094cb03ec49a88a5143d228659788a11169291e59a855f0a35228645088be948b227c41a82209487200443e8220946b119c10e49fd93fa2cca519c5a304f5117622e843c88cf03f407b87a708cd1d4e06480cd04350e7e3a9875487370e6c1cf8b3e94630b5c1b0857d110a3592517c05500ae08a2516ceef1457254c781853680bb017402f8228945319ec5e0867c8f071e1c3c14a278f6e1ed410e439f9d260e7c74a4a1f8baa221c36b439b9d2a0e6c7494a1d9d262ea474a48d192820e9c598458191a2160250ccb3508ae2ebc28e46c9965e27bc2e786c88ac7158c5878b2c942727bc34b4a11965e229c2144a0b836e2d5c0da4a018caa32cc1268cdd1246) (ReplayFast.packedGroup 6 0x43c089842a857f181c1804067960a019a0e8cb33111e1f0a0cbc5cb157d05b644388a30dad033e4c889aa817b1e443cc822080cf07ec25884b300ce176450c406783f62ccc25884b300ce250409c816d140602f406780bd166612cc2588067128205b450181fb0a2a04e45538aef159a1bfc0bd8a271775033e59684b30962250428a84b5154e19244318aef159a1bfc37d817b12b902f625984b1166a019c4a0816d03f6145409c8197166612cc2588067128205b405e81fb096212cc4a084dd165e280c28a8139154e183457787b5085616cc06785c104bd02f625984b109ba019c4a0816d139e2cbc4a081fb0a2a2bbc5998a03154e02f409c8b2f0f6a16cc06785c4817b10ac08a811317da19842dd861902de02f44108646832f2cb406884dd165e2ccc50181fb0cc212c425a84b3154e19240e387b315de278400082e705ba0b545798bb914b6172c3ec416f822a044c2dd86a1178e22f2067c1110f6a04e40fd8661057e00040cb87010fb21ecc067416d83f6145429f8b3480cf2cd41dc8066826f37241348dca80cf2ccc0e8813708a20eb450184b3096207ec553851500ce2b74577816d1599019e25981fb0962145406381d10c2211441d68081096e2cbc03384b303f612c428a8b3303a2183422883ad14062a9c399849480cf2cb432480d105261f442db89e102a6019c363416d914609e2033c22d0122019c162816d02de0b22379c5bb0ba6170c5e886a0892b2bbc5f68b6514850eb659a81fb096212cc1dc83ac88a312cc25881fb03a2183409b8b350cc22ccc25384b5096e2a9c45d84dd165e280c1dc851508a22cb43248a77038e1ecc57789e108560b9c08885c505ba1f645794451940607ec28a87b515de16cc215849501f6114224acbc3144d11462e082bf857e28cc10e442b8f0a294c2b9889d0dee08821d6cb350a7e14520e8c9cf03a10a7e0a986c683a312cc25881fb03a2035c0628b350cc22ccc25384b5096e2a9c14f8a03075a054c4f083f70a2a0b9c16e8b94875b1d3c59a875114ba1bd45288aef07430ee41be429f896612c40fd874f039207440628661094e12d425b8aa709ae136459785cf053e192443183ad02a61d442158a85074110ae26c84d7165e173c25384b7154e1d441d081550de629e457c85e6875b035c59a89e107ee145424a82e6853f20a44118b370b7619ea0e8c1fb166612c425981d113b622443a7859883a3273c14f8b2d0e6a12cc25881fb02b212d41d684a7096e20845998a030cc2114433b87af0d4e00fc3c2834f0bce110c54c842b03a2147a179caed05e51cd65968b33096612c40fd874f0b32221c55387b70dfe2eec51344938dee15ca14fc4b5075a07ec25884a709661cd4152829f054610ac01f89cf09251cd639a8b2c88572cd41a7842b08ae145429280c701551d465a881c90b751d3e59a83af10251cd625a83ad0cc22ccc25384b71406208422886a70d4a1e144e787350cee1d443a785e6811305c404444518dd600fc13684510cf52f4e422883d16812e061e6835d00b10f461e8822094932e0459646fb84721bec52489e0851f2cb414782ab050d2efe16f86f0878327bc1e04bb9977e0872419c42f106513ee30f84fa97030a3c15682869493292416e82e696231ea41804aaf8c8a2712462c887118928c649082208fcf24cc4f489c485ab0b745278be305a91a261e985b681d703ac3f345118d12144244bcbf9112d25765dc821c81570d3c1a980ab155d225e4e789330c8a27b44e24735835e260c5c0471396221c4c39a47bb8f76225a127c7bb049e28c215bcb110f76093c15b42db96221c4c16d46818e261a022facb110e2617d2384c7130e112546389895c8de32c4437844f1849e1eec278473d96221cf229ccb110a71011e12780468a972c4412787bb12a2152a185c7bb049e0c2a16fc24f0f760b7a31ac24f0f7618d2242c24f0f7612122accb110f76093c4a885588bef093c2fb495b849e1eec4ad4361849e1eec1b042d7849e0b5a126c24f049915f63dd857c87271eec12783928e2b1eec38a400b8f76002c6cd8db084931c4c12445118e2614425e6cb111d652f2e3dd8d9897931eec6cb4bc596223ad25e1c8a311a52f064ed881087a32cbc44e87ad178e0f425dfc54d0dfa29225dec5cb0add2eee42c8bb98b922b9a0bac6f502ea2d525d9c6f514ba2d52415c7fd105500b6019802c88a311441a74bad95da2b325d5c9f311690eb622287e686c71eec588824f06c61bc450e83ac9753096c6d94ba582ae282c045822a93432cd41be81fd07a51b560ac86d5180226825d1cdd51b3e18ba5d0c4cd036125de2668a9912ed2e7e2e7813d026918e631c830e973b2e9c1a64b9b95322d724b0c9ef12c1002622f80089733187c46a4b97827a2cea5b1c89116c505860b0814f0d8d287673e8a1d1cfd1c4e7dd8aef1f7919fe3dd8d990e2519a66e1866884db19ec5e1867e84d309b4134821e972b14fc5778acc97272cc449989cf0d9d1eee6c68d8f03f707ec59687ba97230bec10d4b8f899a1f0a5c6c039071607821d1c3a3166a157c3e548db939a3d9a46ac8d511b608721fdc3fb0aed1f0e5998a5b0d0d06360c687c2970b273c4b94b838cd618da3a9cb2d05661d4c40d4b81807e19da5bfcb3314b626025b5c40716d610225bdcb2d0566034440d4b798566)))) (q (q (ReplayFast.packedGroup 6 0x19042ba864510c6038c21d842d04222d6c52481c116660dcc54b8b05137622440fc829307721164505815902ae054c5a982e10bce27842ec8a5d05f62864228835706fd0846041803d165a0a4c0fc857501aa190405480850dfe038c4318645077211645538b3313762bf458085d3117a1e145288a4f04222bbc16e824700b20ffc2758241109213ca1b9c29307721164505815702a6278417d82e704e20d5e1e6805909fe14d453e890a84e30d5c5ab835482432a544a5850f15c22942041cb0b01061ce401e8459154e2cb40bf80850dfe261c42e877d024209c216ac87d14cd09c65ae820f10ba19141dc89bb15fa2c0445e82110f0a2cca108c6ff14a2293c5778ae105ba0ffc46386270a11020e585808282ef280c59941718eb22734418895081071ce459680d103f205fc40d886301c60abc4e7803d03f220dc55386ff0efa02140418b5d0ba220041dc8b0515fa2c044e18b33041e1bfc0688459062a2ce43af817708861e141bb8a4f15de0b744cf851b06fe02d44854083954e0dcc48088f90dfe0ee45478b05172a293c57e8b010a362aec3768211166614ac041408594062cca041ca250aed00f6252803d092a2c2c5828b2d03f200f4068881b10c62a9c0bf82b301c6139c277838309da09c42798085055e060c14982d5165e2ccc55387390dfe1df440083b911b2273c5018b59099a2a4454a8b011386194c5018739106e173455386ff0efa20041dc845b0902005418d80a3167210f422181770f0a24e42158a4f047e246c0b88aef15c2267c28d8abb00b20ffc5a080b5010609bc31389a5015621d44ce81a70f4e08b2329c37d0e9e2bbc0bb842a894b2c1459a4495961602a2219c29303f2194a0bbc60d0b3a052435981770cf50b5601e82d5160a2cd216acb2f154e0b5439c843316650b5659780a905aa2cca219ca030bd10b565018be9154a17a2054cb2d05262d2a01ecb2f154e2c145858b2d052600f4054817f0e722b72054cb3516162cb40fc83b90c8a2cbc4f788d9050e218c45e8b3310662cd44488a9714060c0452e8aef113100f659a8b0b165a07e41498b2f13de236455384a516162cb40fc8293077219144f78aa702fe0a14143843b085a035c21980d510c6070450588bd02b2055c0a98b330436280c01e8b3307c6222c24a403d88a2043c16a8b330602297457785e700b21024266803d015112962e788b51146129439c898691332aec34344a5965e23644f785cf0c8a0a1c43184a5027a22fc30f488b95de2aea054c21f01520d5a43fcf6f14be3dc240fcb2f1256207a438cb3315b61e92344c689043511161dc8445018a10f2433c2a708a62c9a378cad915a62d0216fc2df071a1bc2411c5250a391f66062866110dd0b56501878505a91bae33686f0833b06a40ce85768d6f2bb45228acc8d6b2cb40fc8abc8d1f1e9c3d4821c8d0b11141a745af8b5e1a9c3754665913221fa2e0c3010fb112ce35b82210b861ad21f2c3b907c9129e156828d050d0cee44885e2840f0df41dc886e80cf2c14033416596662b6c44782070675019e03384b3166a2c2c19440eb97c61252033c067166a12cc5858b2d16e61702033c0670cc22ccc49d893f166a250425884b3154e280c1be8aef0a7e03ac26e8b2f13de0c0424a8b0b08a2218c2e040eb8a7e2bbc37f827910ba22bc43e8801044226dc45e40678cc2019c4e780eb165e21ba075c067096a12c425384b30c7e21744e7866101d62c2c5968b33096e280c37f84db166a2a9c0fc8a190bb214ac0128bf9151629cc4e28801130e1df40e8868f10ce05922bcc8870d0d009659a8b2d03f2286429285290a5617641498287051e08dc11e829f0cca00940558a9711221cd43d88b530af103ae25981fb0962019c50c85d9096a129c31f885d139e19845858b2d1666280c37f84db166a2a9c32482930a5614a42928bf9151629cc4e28801065a1df40e8868502ca18343d8882301d624445148099007e175a0b2cb3304421e140b285e68b8f35942e3486f91b220a64f789c4904719843d880eb015600fc33e47d9892a1142092c1250cf5019e03387d909662c1c1948b14904318bc3354813944a1d723f2ce7f165e39a41c6888a8fb3019c2598b3516160ca23e8c72f0df2283a3e1c50d0a291ece4e786768ca70ae43294791867e147a2e3c5f70b8d1d461f9860d0b391cd63088bc08af3020411640e98e02056436340679666019c0748735158a0ee42bc473581d20ee459a4207840e1a1a37dc9f713ce143a074cb0501d11afe440821f0c533b9420e8ee681d32ccc50180670962129c25a84b709662a9c59a837d093203a435f80e9096612c41be84991666280c0338aa70e661f4457786ff10ba200431446bf965a035406b829303f2192443187d115de2b3437f82dd115e29443fa87ed05ce297409f821b0442054c41a85c30e3e1ddc3cc81b48c5321c431488af10de1fb22e3c57d11be093a0e2ce7f165e39cc743890281d312cc258837d09322cd45998a0300ce198425384b5096e2a9c26e8b2f039a07143e88aef159a1bfc42e849505ba228c3fa87ed05ce04fc21585c715a2147c07485c1096e129c28f8025154e1ccc3c08127025a1bac15281b502b2054c35f821b04622a243f245c1965a07e43244495822204542154451917a23021d6cee51dce22044bc858e8603) (q (ReplayFast.packedGroup 6 0x2cb40fc85a1018609fc07186b51df6149c01d8b2f1bc2099414780b302a60f4c1ab84d10a52220a059cb2d03f23784293827f0d6a3bec2d080c304ca0a3c0718b2f00760a8450581af0166132c225852504b208bc0734899854206bc0d8870d16a60aa41e98543157520460408810846708cc11645f98bf20eb438947bb8f760b6a1aec03b10ce0d7444c48bb87a60d5a441c883089509963ab8d531aca15b47348299017e19fc5e58af5179236b438b8b450e423ea40718b330b223d2c597838d007639fc0fc82a11ebe3dfc6d982a91aee2744505857d099613240a98da907a6204c1ab8dc91b960994225435d86a60d741af81db03be0f3405580c700b1226637f885d0ef9112e485844a911707040d8444b889609c2441c0af015521d63d488f090bf3b9477386bf0842106c0ee4311870a0c42418c09307fd20be7438de9061e39c2410ca91118d1b9637b8a5d0dca1ff63fe86c4844f089c5be82288fc713342f3475f82a6095a3aac57d1b511c262be862e8cdf1bb46e9857d083e078a335cee51dce220431a416f8c3205ba329ce731d0d18d64d7882e8b6b18344d7859c88d309e423444ff945639c47778e871db2129674e8bcd1d89107605780b303690e3e749838f1d290ede4488b6686e7170c3bb42d590020b52185c785149d0aa60718aa70c69095e149817f141500f6585803c838b04dc047c00513a900f61b98b2d03f200f40bf8293011e158c1b9408f839a0a1a01ec373007a023c5998d53053202fc33f8bcb198e0cbc57a8bc91b5a1c5c5858de1168a2cb40fc82930ac602145828fa916022bf45fc8d651df6273c7af8ed1154e3dfc2c88a97151e1ce42ba871b0cc233744e2892310de27942e384631cfe36a43348ded168e0e5412b83a71d761cd46cf862d1e960edc12d8dd31bd20c3c50f8e8b0e4a241c29c8bc51d921c2476e8bcd0e9a07141cf86370eb219ac4a884851eee35e44268f670f2e2bda12bc56316162cb414981f9154e2fe40428a97151e1ce42ba8661050e1c6c3978737112237845808afd160a273c15485430f961f2439a87b116c62d9c5a980810c0e08b42da827904ae220c4be88728553354c14c80bf0cfe2f2c663832f15ea2f246d68717168a248c66e85c71b5219a46f68b47072a39fc43181f9010a359455385611bd20c3c50f8e8b0e4a241c5e2873d1b6622442c88fa90ac63d7c7688f7f1e961c245e681c50c6e0aa437f8db31246331c5ca8aef14a2295c3aa866f103221dc6cf830a85532aec28d8b670a56295c39a866f05510ede6a98299017e19fc5e5832f15ea2f246d68717168a36a43348ded168e0e5473f8ed11b6615843178de9076e0c3c31b8a1f1ce607147458615179a1c945e285390e110ede6a9866b12b619bc6bb879b1af10aa66cf8820811f2ccc58583730ac62c1401e89cf0b22023c6a98299017e19fc5e58cc7065e2bd45e48dad0e2e37845a28e690e422cb40fc82931f52359477d8f5f1efe0e9c1df83bd1d7627fc2ba871b0cc23374491886f0b8e2cbc73f8da9071a1ca433485391bda2d1c4a98e8b0ca6096c7a58830811f2c2c1b98563160a3ea45fc803d154e0aa456e8aa717f22c2c59683730ac6021401e8b051f520aa45478a91099a16447348de115fa331c1978d531aca15b477d89cf15ea2f247bf8b2f1cfe0e3442f825b0a861f2c75d8f4b094a1f8c3e4825b071a1bfc2c88e690526354c14c80bf1796331c1978af5179236b47af867f011e107424a83b706ce0c64189815316d9107675d8ed109fe1afc10f82db083a369c3af859c90bf2fe401e89cf10be354c14c80bf0cfe2f2c663832f15ea2f246d68717161637845a28e690e4239fc597838d0e5236cc6e086ef1bda2d1c4a98e8b1d422f1439e8aa717f20dcc2b18085007a2c147d482a9151e1bfc2c88b011aca15b477d8f5f1da23dfc7a58709179a1f941878de90dda15f46bb8d790f2a2794090485f938a1912424cd771af2078c11d80bc90671c6c1438a0b01320b12418cd53053202fc5e5832f15ea2f246d686691bda2d1c4a98e8b0cfe1c5c5a287210e5214e476882db0bea22043148e8703c639c41c98b4c90273b446e086ef1bda2d1c4a98dbd1ba61c9c7458de91d420c3c5e28e710e7a3a1c2fa47e388c62aba3afc6111b3d1bb66d48560876f0edc3be885c855316446a98299017e19fc5e58cc7065e2bd45e48dad0e2e37845a28e690e422cb40fc8293010a3bec4e787390e6e15d438d82870cc233744e2892313de118c2e38b2f1cfe36a41c686690e5237b45a389531d163a845e2873d0ca6150c12083ff05ba2b3446987eb0fc60aa413c46539cd23d7c7688f7f0ac237a41878e711d0e3d2c2fa46358166026427582c50bbb0b3c27a45619b6627ac6de8ba289ff102420282f50bb913ce6f4830e89df087c1e6831089db15f46d48dbc80df01bc36144e78ba2261a047c08f00b2266c16e84231026293a252cd53053202fc5e58dad1ebe3b4433f8f7f047e007c01181e30afa36a416d858f106a213c42f8600834f069c0ab8b8106a5125601c838b06a50e0e6638cdd124618d21b9cb05166900f62b0803d160a2cd2027c5d1009d00f6585803c85cf0bec17343578a6a149428d42e180b20f32123ca0317c62bac090421185462c9a041c42d069d00f6041803d165a02a414981f9010a) (ReplayFast.packedGroup 6 0x331a0a6cb2d0b5a168202ace8701c10096376825b1ba5001e5858007154e009439c8055166502be37c8a6a80ab2a5c5018b5c807b3b94773841b08422cfa012cb2d015e0a4c012857503f22c52012cb33162a00f4057814d000e009402a422f966a14fc1d0405591222a5c59682931396233c58a86610a7e07e458289c5050e147411b846301c6176429485250f622d8c4378b2f09c6134c02a8b5314fe2d6202acb2f06062c54596829303f214fc54b860708ea175402a41e9839a35920f3cb2d03f211ec23c822e829b124401e40af8ac62c52003cb0b165a001c0c18187007a2c1459a856303f212441ea409d9bda2d1a012cb2d052607e41718287029a038c04e4007965a0a4c01e8b05166a14fc2b181f90aea079c7348de11aa60a6405f867f17962cb41498b05166a02843ab8af5179236b438b8b450e42158c0fc828701c615d43308cdd007a001c599853f1f522fe47688f7f1df612441be851d046e0efc1de8f4b0a523aec41d80af198e248c4e7824f10de36a45978e7f0cd20e346f68729168e14e44a98e8b1d422f147648edd0e9a0e7c0128b05166a158c5fc8a7f14e21cdc3978b350a7e2cb40fc851d0a4a14a42ec837d077e08dc1498575050e0d7c07186611666273c43789c5133a2cbc231830309a601540a983d508de00cc05580990a3d00965ac8a6f02ca3bcc54989cd0d023d4c5158eef1db23b145e687e5061e37a4376825908de00920f3cb35086e035406b876706f9059642f87710d7d02be01d870d0b59001e0038b0516690286596856303f21c6a003c007166613345538a0316b9027e485837e800f2cb40fc82930ac61ce414380e3007a027c596829303f2158c39c803d0aea0a1c582835f0e5e1cdc3308b0115fa038c5438a7f0a7e2ccc26580af099a273c43789c5165e118c4f28303009a124428e82370bb214944ce805502b2054c2f3812f08de009c1bf890b000e143a04fc2e3029a027659784e308b2027a02ac575009a0a1c38d8a0b01322cfc20d8401048220cc16582cd03d2028404e8019003e08ec02b805503ce08b40b280bc86bf19842718b2f10de273a1aec76707a90d6e2118634869b154c22182108097016402589f8866736045e440b381660d3a178c87713a90b8e596855f077207ac149854f01aa035c3b3825905c50536596855f077207e41498aa70c8215d407180d501ae1d9c0a68b2d03f20a4c32080e309c60dd404f414d85c6054c0a6841d1066177427442e381aa2784190876c85b70bc45b642cf90b60a7a097c46f025d0aa6292852084cb0efc418409f965a07e429f830305260ee42af83150c8202a41ff80590aea090402680d7013a04bc04f8153059220ca12cc15302d508de2958544846711ac6bc422f93c215d20d3c3bf16d1068e3048874825f0f4c459821a81c33a745e640c78076274201ec03d160a2cd2059c35b069902c61718784812b374c417406b83fa07fc10d403d961600f45538563010a01ac04a80b10e7217a459940b1965a07e42d089cb0fb10256596809502fe1ce40358aa715b9025601e803b00d62cb42b1808503f2149c13f85a110c619844f788d9166624340e688d913de2a9c2e78961027a02c41b884290d922cec44e87bf026629c404a40b18b9e23644f78aa704e20d3c1b2881f099a1b243c28921012b179c0aa822080d7158c01e806b010a2a9c04a873916ba2a5c5994095965a07e413f81cd165a07e42d080c30a4e2ccc54b8891007609fc0428899165a07e42d080c30d6a149c5828b3311222a5c4e588cf15fa19844e289e513e2118c13f80e3010a2a9c05784eb09ea0b3c04a8b3302b2054c5a985e707a6176428784d1000e0b1204ac4cb165a07e42d080c31666272c13f82a1141620cc04c8095074e0f4c11e82370d8e14142c48811045d02562a18b3311220d5c26f87c9167e1ec45b185970e0e106c3e98233080901ae597838d007a00ec7348e7f165a158c04281f91bc20a847af8ed11aa60a6405f8bcb0cfe2a9c7bf8b331e96164405888e5062a0d6c18983191df62c147d480b30e7205fc0c189ff151e35941e985ad12de01ac266834519ba1d5c04a834d034615b46d982a9089e2f246bb81ad1d7636b42be81570e2e37046d48561168a1bbc6f78de90e422d1c187881312a617e2059cfa9165e0c5477d836b06260d9c59985911e960e3401d8e691cfe2cb404281f905423d7c6a98299017e2f2c7bf852704fe16844cc875701c61c340a98af5099a132c264833314162f240e082a9013236b46b2825b01660e9c75d80c70a4a096411780e6818f35946a98299017e2f2c6d68b2f071a39a473f8b3f018e37847688d53053202fc33f84190836105c77381e30f75031e49780e08167150c12d8fa9166616447a58b2d03f237847688d53053202fc33f835709be1f245b58b3f1d76074420d841710923b9c3dd40b1966616447a58b2f071a00ec7348e7f165a02140fc8de105423d7c7688d53053202fc5e5867f154e3dfc059873902fe061c0c18d6507a635b45828b5d1f520d5c26688670d0a0d3c1a984951df6113c058835f070a3aec09b835d1aee06b46c08157034e2f241e689fb018e36b416d844b04c636a4097857d05b215b41578756816700ec5978b2d03f209fc2d080e301862c1405984d5149207044e882570996054c45d844a8167))) (q (ReplayFast.packedGroup 6 0x247c2e447139b3e36ac6e08717011e0d1c04e89530e2613cc012856d065e280448d8cc68ac3337456e85c9049a39fc48f856d1b3e36ac6e087170ac125765978adc9237206c01d86d301c602ae157846f01551fd62c7891b0c011fb637f8801027f1fb409f87f4924b254449e8b349207254439b872f04bd12b6596820d0192206a0b1cae50dfe12b44928801027f04fc0b1482590d61a1620f82328bbf2cbc42a865f0b9e177c34289028e43124439085630e42254429f893d12820df2390c951127a2cd2047c6ef011e21dc19940259b3e36cc3db88250049023e6eb808f0e4113c6278822092b700ec0c1870c92a322ec58a416394a222bc0b1822090b7216c4cc494b965a0a4c42d871a9287173c50947219bae1bbc20f87209273273c41449378cc202ec40e491188fe11f4488492b8c3e1a5a490c0dd08e124562e7813c92232cb44f0832888130b744bd84088f5b043c278442f965e10bc3d685c508690ec677783b089ab02ec26a4907874e20521e5cb2d05620f2a481cb2f10b227bc5cb43a390b20e8a47cca3f0eed23c650f8e8a91a73bc41d846898b4e1a2245dc067045d0bc65718af105e122d673f8b2f1ce63a1c1c680e0891f28f424748998cc22262459c21d0f421b7c2cb48b1965a06241948b730dd520a63228828913717645638a18913327bc4e2488b83f2131a100c3ab16ee0882056c0ad0401220e034821e90fb221c4ba487586fa2bbc37f8a4a90271764563845686571bfc457424984920caa1d0c6ff102503ae07583a08e43078c19946859732284a0d3c543034d131e1d384c68ac336cc7a587b71b4e1bbc6de8721004a1ca43dc853912a61cfc745839f1d42158434248478a7e26841ea411f93da047a3c6c78d0f1e2d0241dc74f176a0bc224cc49909221452419cbb508ad117618a845c906300b418e850c89ab0a6c0bf84d4905f09342b643c59d421eea1e1cb2d07860f144f0841a8cdf0ee4417422f813e124411742f1875e131a012c0250cde374c2be800505e108be5828563106208bc04f4831800e225a411cb2d02fe2452229c52908a629f2114c52b00fa08a2299c533104520be29f851482bb173c42e815c83d32cb46b281e9103f05fc375443382fe10ca409caed114e292a408cd9f1b4e18b401246379dbe3bca0efcd7703be35e2131cd9f090a2e0c5d4863684c3098c130890a8fe3055c0ed8a0a846708cc6bb47e993fe0c9a3f2cf6f14be3dc23eccd77017a35e23e9c5c30ef11cee598844f113502e6009801501711c7659681f90e750c8e008800f06450e5638e83948fa32d141ca47218e3a1c821a3cb450e41092612483468e7b2f1439e47bf978a3b2a3ddcbc51d910c261848bca817f02fc5e547b99bde2d1a3dbcd8317911e8e18a8b608783274c1e0440f949a2cd212ccab3081d07b60f6825886af0d5c59a416d940e05b23c8c20516f11dc65b78b348a7b14f459a459581ea16523b6c113126d1cd607d88d28903286c24041a3927e068a1a6c4cb06991bce3d387d08c0b181458846ed8e6a2cc236ac6d516651b4e05b896e8ae31ed450486fd0ae10c1e16e83068c472ca4376402d830e00b2254c7b70c46215425446cd8b861a6a0ffc1ff00e2089204fcb0b013d032e57686d2810f13e4366850e80df032c043806e8c6f256c31b433d867a1e422eec3f30f0a177411044f182221bca187c4f1061d1d5e5998a971122165a3a6c9ed0c111c1e37e87a70fe10f2e59682930795020e21d8082823f189457688bd0d3a047c3c28b5514a61bdc44f85ba8c97192c327821c813f2c1404f46f98c3a263204fc09f039a2cd4596817f0dd6158c59a46eb965a0a4c0fc82868da721f435b46b58c3618f2342cf5f16663d2c2c881708d0315f431646418c5e21242be44d1965a0acc102881a874717243ba4175965a157c320409f960a2cb40038aa7166a05dc0fc86810772157c1ab8175165a157c0fc8aa708b60344054881b0e72218c07182af15da1bfc5ae832d159a0bcc26685d105ba2cbc1a68315013d05d659a8b2d0abe0ee40ba83a309a22ccc2ec8991176616ec32289ed0a12262c4c487e9149505d657686ff0c4a21744578acd0fde26140ba85bb0c8a14222c4cb2f11b21622340c007112d13be21c84ee8cff23843dc4641840a2dea31acaed114a285c56642e786260b9a304cbf9138917e64bd897f1495177644f888f0da5162659788a7175515ee576862510ba1bfc2c54561978a211c54945538af60ec22a2caf51791147674f8bcc86eb157c1ba40559ce20152282c6751ba5080605a8b3e8097012c204416b843608040b54321864222c2170c30305c113d659789ef116902be42e80ae89d7170c350440180be1002274c627128504ee09d89b50279137e13c8a8e84cb118413240b38076114c26580b2819b056435d402d819a00b226ac2b90515112e3cf87dd044109de5e7827688872a5c21bca0316b910a654b8b588847108456d8b32884306dc0ac8596883b2cb413f83270186143220dc9ff0ae9106652d889d14a5105e3d185e68743045c088811512710dd622c831508890dc63fd89e70be50dae57088c686cf05fc01d829b111609fa1b2ce69165e39fc1c686ea85c70b8c597435f9d263a545958a3085c709e44518928859b17144b342cb94c2231a092c1250ced08de3ab832f0b0e) (q (ReplayFast.packedGroup 6 0xc60618031032529be31d854d16b929ae5858b2c8ad307e42b440f38aae188a078c0f301e21a0c3114a678e3e2a9c5ae4a6182fe031a2c5caef0dfe162a526c4c5062e23aa4cfc07d133d0be629f83a705f1291659a850d1065246648c843483e72ccc3738a9903e52426484821e94872cb44ff85a0947b218c312869694230c545084833966a20cc28d440b860611842054a338e3e1fa2518caef0a7e1bf42b947bd95de14fc525454785261ef216dc54705b5199e29a86669457273c30388268283052c0a087ee942f00cc03449f18c8a27b428448b388b62ce2184c3091aee02fc14c8d53171635e206cc66101b10fee1fd8b3082433004090439391662cca0c9c01103250d861b0839281ff03fc5974847908e2cd21e1cbb1078511162af844492df27c459845f5831225ba1c7c38f165d14ce2998b3488a70c5c2fa433f867e2cba153c2a708a520ee41d8b349117222c59a44c7898e2cd2337c66f166924465db89109133031444c4a1396162cb2289cb350a261452036c3bf041a030403645b7877a16da433c46310cd05de406817689b313642a2407b80f6017a507c01d0032078a504c023003e078a031c03b0e1900ae052802b00c527ce3c28221113e263a074c6bb01d229423a1c9f316610b8659782e106060e023a0cacf15aa2d0233bc7410e8619da500ca990fd127ee1e68b2f06fe2d6c1c049f9953213da4fbc11502222a9c59049f385d60f5a4f8c07b13d7104c1ed49e7898a031a32ac6550435278e472831710522cba4d9c3cd04c201ec113425583d60a4c12a49ad802e00441e9854307fd268614a852b03f22b2a4cfc1f90a56258a4c5c563160a115a3f4ca030fd11eae4e9881888070b74453840288632cd43d58ae5086126265568a4a87270e4c279462b9de228aa02dc07b00b6089a1efc70b166210e402f83df0c5626ca3b4c7690e7502e604980b88c9b056437381b487f719341fd4985974e0de24bccb350a7e1d9c28c45b788fa16da4bac2a5053619da4b7c7390fd32a9c5ae46c1965a16b440d820d0fd11616596829b0b090f6610d846f0327064c360405f966226b41ec405b9662017c4d6805a8ddf369c6e186ee8fd32cb414d87e892bb007c00c808d087210121d0caad0741254630889cf0cf5249659789e911b2229c2b7405b80be016c1ec418b83162e6a3a6c6450e99141642e86450b9e284a02cc30300b10ede1db8b3287270cbc3888d6d066636a41c98505061d246e3c280b10b8a1a6a391cb31127e1c8a361cb310d8602044e7859c921f2c1459a41f7965a07dc4934903880a118c2b74811965e229c4f9856e8c732cd42ae88148afb2cb414a81eb121d0c3e19787111ada0ccc2b6857d1022367c242830f175218e2476c4c511d922d60c684c5097d0dee1bd8b3290fb0d94381486785ba23f42fe48539666223c5bf48278b7628a21c7c385071d1fd65998a9914061b8a2d8c5390e7d15462a885b08df32ccc36e8a090b2d09861c2838b04c11b8e59986e314ba179a2eecaed07e61be42ee4267855a209a130c26704c10e3e17a838081ff038445a838f01fe04dc5c147a78f061e02390ca0710f90dee56d837a89ef2ccc3c286bb03a213da1bdcb33153a2c3a135c04306f5099e1358267043d14ce239853282fb07f40be47138c4a0fcc44f8aed131919e62ec85968b4b169410e46678a762cfa31fc5d113b102c652b8a590161188e29d80088b03272c2c089c48c2b369c4f184f28beb131431f45b18986219a26cc6170d720cca19fc04307162762134c459087908be24c8f5e83d3374c3dc417790162c9413440b394a62f8c527409f940603aa047c5b10d4e19e2012caa7161600942b18b35127a2542012c025013e2cb404784d9045e25040fc893d0931027e59a893d12a1023e04f8563165a027c0fc8293004a22146a982370c2e0ccc6d98299017e36b46e086ef00161c5c6f0809d072a3d7c059817f03d21bac38d8a490ada038c0e08b331e9615f445d85910c46250449e893309e63ea47688a1f06ae05dc0338f7f08862d7473484cd1ce2023c28f86151d1a0e0c39286330e7a0cfc2fa89bf1df50cfe749839b067e2c9a2b0cea10e79027e59a893d013d0e0e6638cdd0706248c10743678cc205ba107cb830cea098a04fc067013d04e63338e688167254449d893f04f102ae59680c510a5023e1b38b2c810b04cc4b34025804a254449e8563166900965858951041e04e4558893b04f2009412f8ac2804b2ccc4a88721041e07ec09c8067128224f44998ed1127609e43d38561004a2ac456e40259cfe354c14c8d651ada36cc05f8d9f1b563704047800b0e2e378404e839504722ac45968b35010a2d7426683571f523dfc7af84430b2226fc7348efb071a254c3948e8b1d421cf47a585f51d0e39c427980250ada09341978a01198e206c059803b19ba038c36980aa8ac325441078139127609e45588b2f15b9058e50a8162841f2c2c107432d8542260a107c9250ac6217403389030e422ac4492817716ba133459681f912a224cc4a0893d06ae3dfc7d48ed1127e24ec37f8f5f1aa60a646b28d6d1b6602fc005832d10021df43f6820f15de2bac445851b1d762ccc7a584430b2226fc54a8e691df625741c687f50ac239a42948b2d03f20a4c7688de11aa60a646b68db3017e002c38d81830e26) (ReplayFast.packedGroup 6 0x1cf6751873c931b3a843df4725943e1c924beca1f1d19254e4a987248f7337543dc44f39baa13ca184c3091b5525c61848dac80170c2400540bf817e36aa49ac0bf1b5918b605f800a849f093c316462f849e18ba30bc24f1b510cbe19786168e230cbc388424d849a185a46ec64515ed01ee03d8b308e4f1c9c59a441b88362cb2078c10715f103b607680f08fc7263459841918cb228aa0afc15f166105460c881508edf19144be4185830a2c4221bcaa5086d05ce0b98b2c8b170ae451e4031863200c2243c5430b1504364318627021a1a8217ac4871669092e226824a803b0bd400e4721926a1c82218ca0508611c665978aab0d91165638b85948a9f0a6c2a7468d813a1f422cac7e30fa115f655585e889b3237426c4567849a1c4226cc5cb0b2908de5358b0b046d0d1e6d9867515a50a763ff86b4846f08dc14c80bf1bc20d1c14e868d09b2093466e8b0d0af908de585823688cb02fc14ec00b1b5a1c5a11bc2370e2202fc0058d531bc20d1c34687171b5a252414e81eb0536159c411429d853a2cca1d2c3a50edd08de38c824d19ba25c4585823708c925c65828b3488cb3784232834690bf170c568446581761a3415984648e33093466e80bb02fe35941848b0b1bc20d1c34682b3161a2b52346cdb300161c6438b86751b3e36aa0ebc85f03ae076401e427784ee064a24ecb2d05261272242c83d0d650aa629a82a8841f1214107468b80fa14ac0fe89708adf1a34345856e87cb286c50a83e486772cd41e7881484330864287415f95b60cea0a8c15102be11fc363488385da13144414a0796662b6c50345318a622cd23e1c7c3166922de59680bb116d048e091856e91a323445628b3493132cd41dc8a468cdb1bfc4c445218a56158c23985208a3b038428e8a1d0cd91d0e53f8b3082c72a9c0b1469f967a1d0a08ec8c9023a1a7a594c6590c3e250a593c2930306054c57f4b2593da0e424bccb350a5625e22f8ca030be12c8618f855b097d28e6239855d14712c4623f829e947307e44a348f9947223e2464c8c90cf9191e354883d0c8d269677289a51dcd251e1d389468a6311cc2984b0f9cfe2cbc1c687288d2b242c4ec459b8d261a543ba41ad8b3606b24f1cb3113c622ea53fc44f14fd2b1e37f878094031e143d08a308ad315a459649e385de16624bec85d12f90c9659782fb0649153e0c4854e8f8f21743e34325864a17f24bec5cf13de1f1a498c2dd05ea13d649884f4833f2cbc46c819e9293359435c8af08fc71bbc04e441b8526106a393c93312922cc429584878a362edc243408b863e278a01ac157011608aa017c02f006a06c203dc43900f6087a2e3c5d9159228622a2c5c70c5d059e3e58db280072ccc7728ee711021afc4be80030fc5023e59989db11221ebc0478167044111e600b8011166a11e41ea42c380522b1a05ec117022602f214ec54505862802125c29d0aaa132c125417d88f605f2392c7250e4e287474547c583f2284a396cb2f0b9e2ab439687c515f32cbc4f788a311aa15ba56ecaad15b926b6230809705f626b22b6c32f0ad92bde59785cf10ba27bc46c87c70269296e12f88ba911b2ccc4468a5b0d792bd60ea878095e707e4596419f965e13d4555819f0d912bc66b683328caf195c495821c8d7b1af45994993966209444c94ad9966a0ebc5234aaf91c6165200ec023003a2aba0b9c2051045056e0ad81730ae5145e28b8b32940f2ccc503839c95ab07ac14a83448aef2cc449985768fcf273c3f34ad39b82375a566cb350a7e0e9c28c4995965e0c0c29f804d132925e659a83a712f1242654b890895972cd41028530872321741c8499588f61d9c4ca8ac7804e17f244acd771af21e543cd8b408e47280c5538a5087272ccc39183928cab17441bf430787a6195202fcb31074e14ac02f42d1912a0b44183477f8fea08821efc52b003e1dfc1ef47e3910218a433587630072282c0d881590fc5014e59a866f0a2614fc5988515139e014c304492991ca0c5c4944a65889a299255ec25f0c1114de5538536956322f4357c7850165086610c86af01612abe21c82ed06212a8e22f8b3e953b026c10d463f847604f41e6863e95231b2c03149478a7e251a297c52f16692a2659a85150dfe1ef2289cb350a7e144a366c78501621b32483c90716692a1e59a8969175e144a53ecb3314061e14110888d16cd1dbe17d876e857f24fc15f43e587ca2cd248cc5c51231242601d84cd1211022e03f808b0369260636a89810d0e13343b246cb899a13145ae412382461b2a484cb9d150d14c659a85410a2509ae2988a7c84af2cbc1e684e304d6242200fc023003e055c3b182568d6b183435a477f899a2a643bf49a7870a269a543c4cd00760d3a53fcb3100fa14ac3a14a7795462a445ae46bd8d0e2f7435e4a4d90b21eb24fdcaa7176527ae597831513f52656052802904351ad635289950d69191e308864684f7238c13d469b88e6293203ccb3100f227aa099c13d0d3604cc11047698ed206c24fec5ad0509269e1768354931b21942bb89a7044122c6596855d116114be29f852e8ffb2ccc50189fc87d3170c3c383e88fbb07ec10288028dc31b843fe43d78c1e18f206fc863057220d206ec0df01ba0f5a1e8c61d132a263211bc0bf06121c446b2823685871c7c2a24193965e1e7c3ee82c307a1))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc14d81731602286c599844f0076092c2c382910b0a168455c82bb03f6082c10685070a161e7c3b484cd09920f74128899315ae180c177833105020f6435e89d7165e02c42e888d7154a1a640e984028f8b11f423f814c8e772c2c596811b16620e9c0bf829b0ed21324227824b0522094403e83da86732cc42958b0b165a2cc41d3811b02fe198414d824b0ed2132439d87c504fe292428d866708aa0aec598844f04a2264c1ed833912411cee5988b0b165a2cbc57e873b0a76222a39dcb0b16620e9c596811b02fe27bc14d8769099213342c38b0114362ccc12581f904fe2924431899312362cf2201c62708051cae52c85a48cf32c2c5968907166117962b18b0b165a241c59842d991b63dfc4e6407f80fe0b622d2c5a5123516de42e894288a316b4140442f965a05fc4a283a50062030414043dd96620e9c596817f05361da4264803b04960a442c282bb13260944177873b08410ea64f7864508a109de48c8277085d0d16598844f04a201cc1ee83db05de19e208dcb0b165a046c102883914662cca08dc3a916162cb45998a030dce2b6c54c839d0bce1ff452b8a5905de068c5068a3509ee1f6c11182950bca06542ae83450b6e186451a863b08ce232c4f7872b0b96046c4b38afd0d6216922dbcb2f09ba0c5c2db850d1332131423f84be8bcb18640d1863b08ce2acc5808a5914ae17c457e8a37147617943f783d713461692533c9ed15f51c4e4f689330e251b6e42886da87a32bb41e8472b88ce28d44658abe87532c2c1d48b2d040a20e45198b3287532c145a08a1b16162cb45998a990752157453343a9966214ac5858b2d0e5600c45998b3116820e9c519847d08fe14341d4851a94672a64519400989ca00221d4cb31089e16b456a83a900e60fb41ed472b9682286c5858b2d165e2a945998b370ac62dac395847d08fe2662395cb0b165a2cbc5528b331682286c59b88d90ac62dac13f886313de2c0454c843715fa1cac2f98b3b16162cb45978aa516662d0450d8b370ac62dac13f82b915fa218c4f78b0111462db433080c30182246c3b380b296db2c2c4934b3b94de1a3c59d4b6b961607e45964b41960a2c2c5968b410aba2ccc5018a9914cd2d065988b0b120e2cb259bc1950315246e52c8a570d3a246a3d3c5cf0f4d002615d8008957f172c13d4a1d8ace161c66e469d8c321a72318cf7f0c6128362338427956618ec21343c99eee0f222d2c85110c22d021cecb33141a0e72213c8cb0b4910961e7883287a3229c4f483d086230c442128427167d280676c835f0949011e442804682e31cfc421839f02e127363878f77049218c428845599ea6280209cce7d165e1ca409c8952856f156477882b687333bbc1cc475b939a1d6a500c9cd1ed1261676f8ef48e933b743a447179dba3bd2316c62d0e2d002e00587168e1f3ea4387452d9f5214b2288cfa90a210f7e54c83de928b11bc50e44039336100a185ca1b061503de07b8a00859f003c1674321801a0c82327c64f157d246648c8b2e91ab27bc4c24523874e148a29ac53516611c9e07b88d481e3251439340ef820603c2076c0ef01d91dc65858b2c87971dc459a41fd87962cb20a8c1fd02a1093e199824e830b07f40c243a586260e92018c00d0061185e59b8b5686670cbc30b4047808e0cca5b4c2eb12112d9e29c874483a7074c5974b63965e2364552809f026610d250ec3a515a9195e4f78656934b39a4444441796662b6c0e88785082d2636553832a8f2f263450e87be8bb7176c4d2879682c311ec0b0437186e22cba4bbc29b12ed1e5e3c6879696af39f459788f116ad240e1e68043043d100e597840312052d865d0842096b704e45df4769966200ec3b443979b96202c6e44023804600841cb435f8212043c1af401b822a045c1af40198032006c1cb420f841e194a5abc3c502721eea5a8c1a30bfe087221cc3a70872266a0b8ca931f5205c24c2cb2f08c6261447d4b4b83022bda34ec5e50d392d1e3c285368d031a0412d4b458a3a3b12515cd6d14552cf617786bc93f32ccc50189f89677187c3ce4ad195de2b4259cc0e10f7d2cde47889248f7739c43dd47558eaa1a023ddc97d0f750fc61f884be8ee307c43b84b2b96163782185c47306162cca590c3af08821172492c38d0789096e12d8b4c915b367c535453580fa22b20e9caa51249010e0e9804300c9148e29a85230a312c461a38d9f0ddd2be6106894c8c6739cc319486d928224f428a4345965a02ec4364289965a0a245c4834495ef131459040598a7e01621afc35f071a2cba4a4c32f1292354a50acd6514291eee1e287bb143b28747434ad58062086a55fc8e3157d0d4e4858352880b150c1dc8404870f2cbc1c3845507012b4e49e88d10a5d1ede3738b32865f0cbc19987b7162615b2568c5d91592146a562caef0a82294a53fcb8303c61c22535c681169a13cc523c25b143d28f612a8db28bef337449185f694570ccc44247318e1222121e5c17f0795099629f830304c90e8e39883a291ab03d459788d5177914862a081f10a41052e0a2814b0da1287e6d98708849b093419987b7162620ba50ac5671ada1edc4a48d53105d1c5630b87550d72354a2cac7150b291a3631689350e2e0d1c34643df874e0f7a31fc63f165d280607e8a00808f159c02347bb9d461eea3dfcea30f7d) (q (ReplayFast.packedGroup 6 0x1bfc5978aad0a0a173c42e80ef0c3e2b9a011c5df16521cb200dc023003619020c9c023003621220b8ccdd124615120a7c1e9148e1ee20a4c1491aca053a07bcb0b01ed057e0f4841f03d21ee443582330e11053e1c18685170505264358b8281ef2ccc5988b2f165a2c1459a8aab01ee05245828b3516623af466387111b3e02fc0428de10b2a1bbc04e81390a722ccc6d38d65029e2cb45828b3503f22cc429583a70ac620ca0a7ca331aa615b42b18b2d0c262cd42a482930b223d7c7bf81f90a56378459789070a7a1c6c01580a307422d5c7688f4b02e23bec06888b281ef173c07b8b2d166a07e4598852b074e158c41940f781de158c07b4149965a2c1459a8b3316622cbc2ae8149155a057c582814e82bf173c07780f793de19142e78aad166a1bfc3b7885d0ba6241c44587bd01ee286c577889d060217b20a7cb35116105265988b05165a28e459a413b8f061b12055c0a301561a0446f824e823739f45978b5b06c503a65978b9e81bb16443ad40b18d4a09b2055c25b0145029637f8aad0b9e217424b40a39b6636f45a6882514d50216388894880c301845828b3480ff2c1459a406197f22c2c596829b00c2158c0b940618ac601845858b2d02fe2bcc0e1827e80f32a942e7827910ba2b1a030c0791616046c596817f00fe02140188b0516662b6c01d8a1b053606c40db8b610996132403082ef07a602ac01280a5014602c4585811b0b0e01e4599803b00fe286c56d8b2d02fe0a6c0db81b1099a056435d8b0113de2bf406e86611236218c37540dd96162cb40bf849c81630e1c5858b2d02fe2bcc13f835704cd02162b180b103aa2c2c5968b2f13de161c599807f154a1b9406e80c3018219843b38085013e088430c85b681bb2c2c596817f0939031e49983d081632c2c08d8b2d02fe2cbc4f7858700f22ccc56d803b00fe286c14d81b1036e2d842668159110e1aec5808aa514b2295c57e837101621984042891b0b4a105c5e789a30d620f5a058cb2f13de2cb414d8ab90b42246c0fd88cb0f3a1bf4247856e80ff158c5858b2d00f205fc03f81a311b223844718ab3165e1a3c11c803107a602ac1738b3305de2b6c2ea86df0b2e29d458c407f960a01fa055c451165901fe585811b165a01fc0bf80b1006202ac063827f01d203741e940e99616046c596817f0536031c13f838d1bc228746a9858719ba09340b9868d126a0d1c04e8e6912a639fc5b88561166601e456d80dd0a2a14fc7af8b2d05360a14060817f04fe2ccc501859106ea3bec2298f7f071a3d2c01d814d085e11bc17d82e71d760bbc1e28b61039e06fc0e080030bfa22a40b840dd802e05fc16781bb0ebd031e58581f9165902ae5998a031616046c596817f05362c04058803100f22b6c01d858713de02ac0fc8b2c815709fc14288630cc22bf448d898105de031c4a083d3121a242435d81590156282a063c07916662b6c01d8b0b165a0a6c501817f050a198413f886313de161c5808afd1236260444782ef01822a9428a82e715de14fc5188ad514a603a41808b51120229c409e8967155209ea058c07916662b6c585811b165a05fc14d8587165e27bc05880c30cc2280c552808501ba25041de83a707a6107411c886316a2172c393813b113a105c11084cd0dca075406340dd9616161c596829b02e605fc59789ef016219840428aa51666280c03c85ff01ba2c2c0fc8b2c81bb09fc28a886315de14fc20c830108962d8c2e5868e810b2cbc2e28085086902c65858b2d02fe127203fcb0500fe01e4585811b165a05fc14d81a3007600c41ba80b112822ebc1de83a707a60a042868afd160208e4599866107ce16044488a9714061ec44f2851708460edc3e687cf0a1e08640ea86da81632c2c596803100f2046c14d817f007602c45998adb11222a5c5018517084605643b2834905ce10742d6850d015502c65858b2d0062046c01d8079053605fc14082e716660bbc1a48adb152e1d940ac8516815706ec363407f80f22c2c596817f13960a6c0b98b2f13de01fc4a083bf07720ef42c688991486218c0fd89190f3e21c203fcb2f16162cb44f7807f1616241c596407f80f2272c2c3807f0bb202ac330889912762464599887111222a5c307839302be172c0a4896681572c2c596817f093901fe5978b0b165a05fc4f7807913960a6c0b9858714321ba40fd8aef154a2c0448c82770326186430787ff10c6214455c870701561634330825f0b96259c21a81490d62239c48b86f10da101e65858b2d02360a6c0bf8b31074e02c4472814f1436074c2ab85550a02233c46c8b2f0076113c3b489a700f213342648763036e056403081e104fa16b404d80dd132601fc48141e19662113c1d38b2d052209441a2860307b1074e5828b0b165a053c0bf83390939053e59883a716162cb405888e502360a6c0bf81d3119e2364597803b089e2ccc1d289a71406078456485030ed201e4266876307ba06dc21085ad029e0bbc06e890283c32cc45858b2d0162074c46c8b2f074a148c0f085ad04722acc2958b31074e146430f885d090d07865858b2d02362cc405888e5119e2ccc501844f0076236459789a70aaa155c14d817f0522161448581e104e21324177825104ce115423881310e761d8c2ec8b6083a72c1433c40b1960a158c2f2833916162cc41d38b2d0236) (ReplayFast.packedGroup 6 0x331c388832f126a18b44918333013a04e473e8ebb16620d7c43b83610c2e124c1cf80dd094a222473489db1031015602a8e690afa2a5c1db88710e72223404783dd108a20f437d4055998e1c446a9832f126a18b4199809d027239f475d8b7100aa064c549849307760b6210ac2150f1901566a98cc70e220cbc49a8333013a39f45b88ebb03262cbc02a8b30834f15d439c81a681e7191407941a7965a144c40d82b10ef103ce59880f30c222c14598889702ea15045968205154e0f9423c866f131211ec59985d913c2144c3d68933139e26445c989ab160625fc4bd86f514a903ce32280f314662cca079c0f316622c1429680b5139e0c0c596820508f22ccc56d826911a20efc182860913fe001c23181a7083607b41614269960a14b405a8b33091e03cc59889cf06062cb410284790a822a9c28a84990526208c0d384630c1224fc13c8ac3123d069e5968205034e265420d40f396622c1429680b5139e2a9c2e7886f127e24ec13c81dd130d02d659680f30606081423c8541077219bc4c48175062a233422c847b016a0b6c1ff89e1030e189c2898269051e250c1c48ac08a5b2cb41028b0508f22a9c5988b2f0b9e14b45968205160a11e4337817508f6278440d82b1036114b64e788d913de03bc4378053127e11ec13c875303ba217407444e184be24e2079c4e1056a03ca161c2c307a9134e152882287132cbc26983890701144e431885910350986252851306e20982291c549081514762dd84eb044107160e28b308a3336cc08d45138a922d9a16bcb0b1659083e5988113022a273c0db41739aa60b5c6f080ab1da21c4402389350666027430b80dd094a194c6cf888101fe083c6d981731ac909861cf826085b31d6416c444d8b6a2cc2107c711008e24d46a98333013a185c119820f01b910fe1cf844c84c31d6421f409596e20f14421836f0eb213f412485110a02236c1d88ed9161612946f08094838b223c4d4875c808737240e282610085142e5858b2c841f083c25241e7965a157c0bf81f90526079c337444d8eb2210c21fc4fd1526092446d85010a21037676c89851526236c06e84fd049214443f28500854710fc59741178222045c389426b889a0a8c13542cf802e060c1674507942a159c51545039eee14b2280cf770c6113fe739897c89fb3dfc38744a78ac21d22250c73d0e91124e29c87488827158439f440b8e7a1d12199c3330cd10b7e28e87be81c30384763411b85be046a032c065165903260648b2c85f30be420540ed8aae03b21e8c55d07a10cc619881708417157c10544118e662c72206c7310a890c86007832087bf148c59a42f9808e1c520eec1f116162cb42b181658526208a0b0c3df166100f60b284c9007904e61ca813882532c2c59640ed857a03b2032c02d13fe252a01ccb2f005a0c7417c82651392118418189ff0436104c206841102c20f3410f81dd008200e4032837902521a0a22ec293174a258c03a89fe85ff11cc29f83a705fe1f0a21fc8d913d21dbc42e88a087ef14ac20d83b510650e5e1328831005a0e5a17ec52b10660ed41d980c885ef184c4bc41d984c226cc0ab822a80df2cb406881f9165e0c541a680a9103600b40c182af057a0fdc22e8833087e14944858ac10d060b0426482fd05ee106c03786510942076427e427b8b4616fc13d409388f61d9c1e98092886314fc1be8479077e27fc585894a81930a4c4ff80a081272cc449980c9012506de0db8b3087a311cc218409381260f444cb86c2891f2cc456d893b118904be132812e88ef39a427f412f805a04ba238c18915ed114623988ec862335dc6bc81df0bc10bb617683108897185c3dd8e7f0afa39a21c8c5c90721015642187171dca3b9c4408ed9135e11dc1198ec506c2015221ac5a9100d011e023808488630c5c476442f95da0d8a211c6f715da101e52e8aa5140622e2046c3a7156e2574046840705ba2e52210c5db0c02213c3be441f9da2152442144198292331c66e89230c5d102e456888484fb263413e44038c221eca0c9c711065e24d41998669013a1eec1e2819306c10f9e1998dbc8487090412183fe87bb02c4591813c87b32cd4564843087af2a9c3f643d18a7e024c20540b18c1602c21ccc2bb0c450e5e3b3851287270eac4ee43478f960d1a1c1ced10a92154a1b9cb3314061e9456889dc86e3152431b4367901621e21b1ca5d09250d1645e89dc8157354c1998d9f01550ce64f68816859716ec53182ca866307843984301894e2cb2165c2cb0b750b36596817f05ca12744318366851b1a9c1664219851a0862173c6ff10ba217a00cced900321292021c03900850ade15b854b1d7615241cc42e5903e2cb214bc3a700f5057e05f862c8037367c38880bf010a1bbc6d98da71b7a35946a9856d02be39fc5b880a31ce23a1c00d8796852322944c7428183f220ea13ec5bb0442051433e42778c361422136c26306c908e63cc837284330a5c485420b81a22c820f4c279158505c6663817083c3331c2fb41d3877a106a0e7c58f0bb60b920ddc54903762cc207fcd9f110218a40dd8a7e8147367c0428da71aca354c2b680a2803703fc00d80e083831d1c3be41bb872e29b41d641b78ea2088207bc0f7036e273c5978aab11b202bc46e88290e6e097a0dbc1b116162c1459a8b2f155602a439c88dc8363))) (q (ReplayFast.packedGroup 6 0xe403f81f900aa14ac58086ff154e203c576821d14062c143798293161a2bf438d84110306061c1e78833175a18d45aa88af123e192c27c827b0f0a20ac305861d12f618f2076cf4b0a923b44209839f1672075201cc03914662cca058cb2f154a1bfc42e871f033e1dbc3d3403996660f645868039043a2cb415c82e480732ccc1ec8b2d00aa08740768b2f04163bec01c8f5f071a0e9c66387111aa60cbc49a8b05161a0d1c3168de1013a0e545878e7f15fa2fe45018f4b0c8a152476886751aca1bcc2b682130e7229c40818ebd0b620e7c0d48a93083e0f1430b8b71169a2bcc73481670e3622343ec82a50161084e5538efb1e962ccc32285491da2261c56184430d2639a45b88413073e06a4549841f078a3af44e78abc82071cdc59986f314062c043228611139e068c12f8279138a221c4f2810281db015459983d91aa62c145868b2d043a03b41cb821305720b92109caa51666027c7af83d9165a015410e820b1df60e9c6638711065e24d41a3862d1bc202741ca8f4b0c8a152476886751aca02bc56e86ff0ede15b439b87d902ce2d445a68ebd0e4a16c41cf81a91526107c3dd8e690f5607e41b940ed96660f64586821d165a03b415c82e483ab107c0ea40ed93de2a9457e8bf91602191456e86ff10ba173c36480ed04261dda01cc53f007103b655285cf10ba0b8c2f987a90c3e1fe41b586a280732cbc12583a7106203b401c4269863a29120b3c16709d9091e5168192843b08741ec8b32843b2c3410e421f803a087a0adcaef10ba2e54594815a824b210457e86e71532280c5808645139e2b6c0d18125162e1f0448e415b954e0cac42e83a91146056c03c421d843a2c145998a03154e1bfc123885d0dfe2ccc58086450d4e174c4f2826915de1c8c52b8a5917a62bf428787fb0ad509a602a888b1659091e123805511162cb2123caef0a860e4a10ec055160a2cb429f888a8217191442e85d309d2042a10acb2d11160b3429f842a83271d6c2ac819284131a9c2de896683fb07f4252408f9ebe023a0fec6151111069e3ac8a93034d075654981a8820f0e7c08341a996663d2c2c8875b034f236c0c9c4fd0a021444586824882df1a9413b416d8c662d120b2c645104d04ae20586710941041e4218a93011d040e55a86bc8107041c0818082824b119c4e7864b086a28d208ec8a3120211a2056cb3504ca02b2086c9ad0ea503ce59a80ad8ece014a02ac055160a2cd204bcaf50ee9020e2d9816c80ab2a9c59886ff00aa1c7c42084670c8a273c0d18b0115fa25442018ab3086a153412f821d16ba19943a585bb05961b8202ac05510ba2cb404180f30f5213ea041cb31012e2cb40d1893b04f2273c3228b33123e17244db87c716662b6c501885d0dfe2a9c30880830eea1e04110841703aa05fc1f184cd0a3e02b4326410b8d4e13aa04bc0970c0a2cb4079c113021e2a9c5988b331406123c372841704f2247c05e84cd0b92193c561817f0a3d02b601f8974812f2ccc5808b31139e1914302885d0dfe2a9c3088a0315b6123c2ce81c904f22bf42dd8a7701062544242822080ab158c02a40838d4e170c46481270f010156322805501e62cc44998897165a08140ba89cf13da2ccc5988a0315b627ec4c881b7010616ec310811c811f2ccc7a5859105b1020e5988897154e184459685bb07ea19ec46485c30f5a0a942d1812710c6144c411828701aa1ce44ff877b000215fa02ac05514662cca02ac0551662273c32280f3165a081455386111666280c04182b309a212b44d686470dfe27fc14382a512a204943d786ab082e2774123408381062ccc2478b3115b6280c02a838d139e3bec3228b051aa63b440798f5f165a08144918aa71bc2025c49f8279088639a404780ad166616447a58ebb1662044c2c7816e815b06a46b282b105c9025e6a98cc70e220cbc49a892319ba0ccc3168de1013a0e545988b3315b616447a589cf1df6184475d8b2d0dda1b3c4378e691cfe2c3c5b883c509260e7c3ac84fd0492144428088db1526210c38b8ee511023b644d78233094a22241b081651ac9023e5988611024a134c0c940559662020c4e786450a862cbc27a886f05ba234402a84d1012e042c1ff4055965a08143228b050a86020c59889cf165e21bc468886d14362aec77d8ed101e63d7c02a81dd1ac9020e3228b050a8603cc5968205166218441dc83e502ea262459985d9011e0c5422c89cf137e1bb418281c90d9e04ac3228b2d040a2a9c35385c3024a2324152803f024e069c2168b2d040a0f940418271099a132426585f5051e0a1c15a810d015a1012095c12b0d4a21a44dd850882df331c388832f126a248c66e83330c5a02741ca89530b620e7c3ac84fd0492144428088db1526210c1e28b711cfe21740b741a999ba2ccc7af8aa7166218440fe888f0bc606a435741fd998e1c441978935066618b404e8395166221c47348953166616447a58ebb0fb208841b0876d0f76253c2498ee7087d064e55386a70b86232409386ff10ba1dda095cb33154e088420b87850dea1334527849506b61022047c9bf165a26242ec83e503fa2cbc2e78b310c22273c46c819f13de1b3c57e8b010e3204ac104808f0d4a21a4284408f96662a9c20b822114e21bd44ee82150ef5015659785cf166616447a58cdd1aa6248c5988de100aa) (q (ReplayFast.packedGroup 6 0x367c1278711017e011c3778885029e191477d8b330b222cc475d89cf0c2e210c5498193145a3b6425288891cd2158c5fc847508520b9439781cb04be23543044009998e1c4401c8d9f017e337449180470dde057c6a9824f16ea02bc442814f072a01547af80b1160a04e43228efb0a7e3b445998a030b2227bc46c8215051a2cc475d8b0b03ba04a449c8de11b6607e4149817f0ac62344055840d00061bac7a58009059a146c55d87250b62218c3c28529073e0edc73487bb10862a4c0c98a2d1db205b45c189610d5a010a057c2b1161601547af8b050a7e02bc2b1888a815f2cc42b18ed1198e1c4401c8d9f017e337449180470dde378404e80b100aa3d7c5828139015e39fc6a98b75015623c40af87d10e4a0e3475d8925094e273c0fc885d0dfe2a9c6b283030c8a2c0477d8b330b223d2c1cf81e711a2182423189e515fa07a44218a93032628b476c84a51112194c7348263112221dc426828111290ac65858b2c84db3b44516862b110218a438181e304d90a0656787e283cf02c477d8ed1198e1c4401c8d9f017e337449180470dde027402a8f5f160a04e40578e7f1aa62dd405588f102be1f44392838d124a129c29f8f4b073e273c42e86ff154e3594181864516022ccc50185910216146c24c83570bb214a4170838708c6117c188863f0c12098c3c2893f1276194c1db8279094a0d943f48a771db21c0c54a8421130a28b44698192815f2a9c46c8add042a02bc39b84e1166104e60f3853f0ac62c2c01c8cdd198e248c6a98b751bc202ac7a580f702fe0a4c0fc87111b3e057c05f80470dde093c442814f02722cbc32289ef051a236473e8efb1da22ccc5018591098e0b341728a4916623aec3c282bb1272000c5ab85b111a2210c1cf851b06ae2aec549852907360edc23b819283cf2c2c59640b180aa3d7c58280b1060611641dc80551ebe14fc1ff86270a0a0b84248856306f902c601c80f71616079a02ac05514662cca02ac90f1616158c66387110072367c05f8cdd1246011c3778de1013a057c3e88d5316ea02ac39280b105622cb414089ed0c8a2bb4582815d165e39fc4788247071a07e477d852b1666164441988d10e9a3d2c02a428196162c1405882b1165a157c140862515da2ccc501898d13f616ec4f842b1962a2c2c5988b0502ba0ac444b8563165a0ab60fc845907720ab2158c15d165d0ab64f6864515da2c9412385d1060612642fe40b181622c520f4c8810bb60f3432a877682432a9c0f440b1966628cc58580b10242085473f8cc71aa62dd401c8cdd1246378405587111b3e02fc02386ef013a23c40af87d1161e2cb412581f9074e0e342b18213160a0d5c6d982ad074e2c1429581f90ac6146c57788330c8a26ec12342ad9df603b432982570831091e5998a03154e1bfc42e85d30689085658583a70a562ccc5018b2d03f22c142b1883302b6146a090cb3314660482101c64513de0a341564121961604820ddc1f9163d04860588b311d762c1403c8e7f198e0e3438880391b3e02fc66e8923008e1bbc0af8de1013a1f445878563048e2c142b18b2d03f20ee41ab834d01622cc475d807904ae3d2c7688cc70e2200e46cf80bf19ba248c02386ef1bc202740af87d101622cc475d8b0500f22c3c73f8d5316ea02ac30b8493071a3594090885d137e191401c8d9f0ca6222420c8e69040636ca090c4a51db2261410a885d137e39fc3228ebb1da2248c66e80391b3e331c1d888d30242220431481bb0e06080c0f18518848f3bec0b9ccc70e2200e46cf80bf19ba248c02386ef1bc202746a98b750156185c7688173048e040a083c36f020d095e59681f902fe0b9418082bb039a072c34a421586de06a20b9cf4b1da2331c38880391b3e02fc66e8923008e1bbc6f0809d1aa62dd4055861709262cb41498b3302060e7c0b941219d762cc4768892319ba00e466383b111a6220431482150e06078c6b2826c80f32c2c46c8563166617fc5808de115fa01e4552864516022ccc37f885d12c22ca42e786a90d5609e4573843703ce048203ccefb127224fc66387110072367c05f8cdd1246011c377809d02be1f446a98b7501561c945998ed1140601e413c85db0896040a10ac4591666280c7728ee711020eb44d7825713d6043c16e8aa70d5d02c60588214855b2ccc54c84371406191426c8aa5139e17fc58b8a6f0f0a181c33b85e6842b2cbc552803901ee2ccc50185630c8a27bc5858b05051a2cb401e888b012b2bbc10a403d8072158c59680f702fe331c6a98b7519ba248c6f082f905261c446cf815f017e011c3778885049e053c09c8ed11666280c5988ebb05623b4466387110072367c0af80bf19ba248c02386ef01ee22146a98b75049e053c09c8ebb1bc20be45ab849316622cb42b182e505760ab443181f902fe2ccc59782cd051a1e145528e7d140616441a683b903ce00f41ab809f0b823d2c1cd89d515de025455d83b71cd10ac60018b571df6040a147caef15ca131a13bced11666280c001810284e32c2c130c56305c9091e08983ac843b18dc3828a93048d084e5828b0d166a150c44542038ac6150c5998b311122276c50183b913761f242e9820310ca29f20eaced1145a18ac07f887c820f0ec40d441039e962d9c0834039961600e202ac9cf13a63af473483c51112098201ccb33165a) (ReplayFast.packedGroup 6 0x1c243928443170639a427f863305be148c1cf806501260d94070837115262c140d44065805a00e459681f90a5600245998a3308ba03dc02c820b1df6378466387111b3e02fc04285950dde027412a80a30e4a29b46b28d530ada28246d9870917062a9c1498ba50e72110c73484ff0c660c747af838d160a03b202cc009165a2ccc02c8a33003d01666f08cc70e2200e46cf80bf19ba248c02386ef013a16543228b2d03f200b4295800914da28245998a030b22359407b8059154e28cc42e81e100f60e3473f8b0f1aa6117402a84ff0ca60a4c12a8001063a2ce42918ba51b66047c39c811b1da2107c2218ac301c23d2c76c8e6902c60e0c1b782b7032500b65858b3300122cb40168a33003d00b659680b1001208fc0168b3112662a9c0fc89cf1666217444b81170abe06dc2088800805b002459880b11d7600b401c8b33146603dc08380b0805b3bec7688de1198e1c4401c8d9f017e02142ca86ef013a28246b28b331466354c2b680550e4a03dc596802d0526055c37f8aa703f2273c11f8a030c8a016442e8e7f0c2e124c5828b0d011a10440c185f50d96200441b877d0b36043434881db0b0602b403287ef007e09f2058cb0b166602c40048b2d1466007a058cb0b00122cc40588b2d00b22c34582805b055a225a02dcb051d762cc4058838d165a016473f80391aca331c66e8a0912462ccc5198d53061e37841318653094a367c0f08711017e011c3778755029e057c1ca872509fe185c09581f9047e3b4476c898501be3aec59880b1071a2cb402c8e7f007235946638cdd1412248c5998a331aa60c3c6f082630ca612946cf81e10e2202fc02386ef0eaa053c30b8ed11db226145828b0d02be0e5439284ff02560a4c0fc815710ba1bfc553823f140616447a5836f016a14fc18186451662273c4df83b91576016a05acefb152602d40c98a97145a17d42c782391415037e7af80df10ba2a9c3228b31139e2ccc50189bb137e0ee42e988bd048e2ac41108aef1576067206fcefb15260eec0d440b59da20e3459680591cfe00e46b28cc71412248c5998a331aa60c3c6f082630ca612941b287051cd2191453685911b3e3d2c0c982b704da36cc05a8efa816300e459780f70252080c00f407b94da367c5c18a3d066101be5538b170e3e12ca02dc3b908b214fc46683ff089a0714313851c80b32a940528add0dfe21742e787390eee0a4c3f840418ece251a004cb3314662c2c48780b100122cb40378b2f00b207e4105889700b200e42958aed165e2ccc50183a700b60f3402082dd06062eb2020c009165e118437f805916660b041bf804100f6007452f848d0e4502c65968293001202c40bf808c81630024596806f165e00b41c68cc70e2200e46cf80bf1aa60cbc3778de1013a16545878e7f052601645998b0517f202341098b3505ee1ce4051820b1ebe10a44788efb134a03b2049c8a700722cb41498b33140603dc5d6802d161a2c140468b35030614ac1e78268811b2c140508b3480df2cb402c80091666280c58a81f900de229c2b18b0505fa2eb2037c00900de00242308b33162a2cb402c802d0c2607e446c8aa50526280c58282f70ac6028406484c70e720bac17d8aef08521b2c37f8723011a2e3452f84ee80df00e458a8b2d052603dc0bf80a080b32ccc519805880ab1d5402a40599616002458a8b2d052601640bf80a080b32c3402c8b01166224cc37f8aa716662c5459681f9139e002450184110fd229dc54a809316662cb402c8009016200b4582806e81272d5452c8a2316062894400884f07f501be58a81f9012610c202cc6ff154e01bc77d8cc70e2200e46cf80bf1aa60cbc6f08595165a0a4c00480b116662cc458a81f91d76280c76880a9161e158c5828afd160202842088059030629dc2218f5f021a006e2108e690036040a032c7e9152a280c53b8f5f1da21bfc5538aeb0842210c54983bb03510166596802d052607e438d818307a611841328059025e0194174848881532cb458a81f90ac6104456e406f965a2ccc5988b1503f200240588a03086602a4068855f0e72206c55386ff10ba037c41b8107126605d4582806f041e032a0bacaed11ea241448084070bb9041e01c8b3316622c545968433154e02a439c84431cd2157c0fc885d106e034440d80df140617d454a829303060f0c6638d53065e1c446cf80bf1bc21654377809d02ea028c3928ebb089600b41c68ed10926041c5538b31139e2ccc58a8a03160a241448089bf138602b45ca80b30d5e2aec5128864820f39fc44484a51db226145828b0100de073c7af8f4b020d058e251816281632c2c01c80f7162a2cb40bf82930141015612d8a1f09e500264878b0b160a0774058800900aa3d7c01c8b31165a27b43228aed1666280c42e8b250f5a05bc3c2853705ba092c14981f90a5614fc2638acd0aae12440ec82d283bb002405888970a160774582855f05590776004815c81632cbc0ae8009966628cc0048b05166902be597872f0b660b8a004c1dd015e01547af80b1160a04e42718009067e1afc66387110072367c05f8cdd1246011c377815f1aa6093c5ba8885029e0e545878e7f06060e3477d8ed105263d2c0f381f90a7e14ac5668439091628bc10f41e79d7616c41cf8b0b008507765858b2c808700e466e8cc71246354c5ba8de10156)))) (q (q (ReplayFast.packedGroup 6 0x331c66e89231aa60f9c5998a1b001211cc0218317154e01ec042838b070a04dc5a68e7f1df60a4c0c48f5f0b223d2c7688ebb007e185c6cf849308320e7c3ac8efb00120c5c1c684c51aa635944918b330b223d2c7688cc71cfe0214329838b094a3b644c28a9311b6140c124851107923dd443d826d145a0d0c032407b90ba1bfc2ff85cf16522b9a032c0690d7d010e42e86ff0c8a2cbc07b894313de2ab42e7896101d60ea43088adb0b8201943bb808902aa1aac3c78ae10fc22f4c3ea402d939e217437f86450012226c03d889b0012131442e86ff03120a4c02188150a5e145457781b1062e2a9c25f8a03004a0bbc016861902961fba016c85d05aa00b44ee407b965a008c5848733062e14bc28a8457154e2bbc29583a310ea20043ba825d0f420b7409f89dd0ba21ed445e860d04be278c47d40438012062426289cf10ba1bfc5728a05127a022c55384bf0362009426b82ef008618340a0897280870a4c0c4885d13be0b54016c23914f22d4c0da4027805a0ee44a08009004e02945978317139e191458b8b050796217437f8043154e1c7c25887df0c1220d403cc5d110ce0c2a021c9cf0c8a2c5c42e86ff1666226c54c8aa7092e170c2e484f70f0a1e8430382bf0b3207240b287d7144204ea016c85d0c8a009c4e78b050a86145450d8b330f92214c037402796162ccc00484c5160a0f2c0d8807900f60c5c2a189cf10ba1bfc3228b2d0c920ca40c48293154e08f40c2809507720efc1de894107a6009c0198a1711e6147c11c80431436002418b84b1010a00b43044043801213144e78b33113622d402180670c1a0bbc04940959666002458281b100f201ec3248b2d056a0aac18b8aa70a86145428d83570a52242c042402d879a219c01640938f0a1b52042c009096227642e88a8b130d01ee004885d0c8a250c4f78add155a1fac54285c080f3002418b84d707fa11cc23c83bf116901ae30b87bb1cfe0f04734403f954e2cc40d1848f0012131437f86f304f2217412c891f007e046404b851e80cb218457585c080872cc402184be80b71c7c55381f30965016652e81bd1602191442e83ab0b761e142e188f9024e1e4c3f988c8809b068c090891e808721b44f1402390aa2cbc5568022801725c4005403d8a0e25c201ccaa5013e1dfa016c23b0d5d00a65538a03115e01ba004c009160a2cd2004c00916162cb200dc52b02fa1092004cb0b0036002401683130052184c064402d807200a407b82b91616158c172401b805a006c5858b2c803700a400d8613001200f418989ff05262c2c050403d805200e407b82b904e1006e00d8b0b1659006e00d8029057209c200dc03903f23aec5988ed1005200245998a03198e1c446cf80bf010a03dc5538a330dfe2c2c1c683150626378477d80a90b2a39fc3948b05161a2bf458080c90822004c1328a77088604347af801a80532c2c5968b05161a002401e8b2f063200a4016852b13da2bb43228247074e09a201ec02902b900b64f6800916662cc44e78897022e24cc18a8a11165e171421181b680532c2c5998a330072002401e8b2f06320c4c03580290a562c141d3802d161a20cc7af82e5071a39fc663892319ba011c3888d9f017e37842ca87290dde0274596817f062a3bec6a98b7505f223c407688891cd20cdc19a81c30a3d00f658580290c8a27bc1468aa5005a2c145998a03165a07e45868095098d00b666e8039166628cc6638009161637844918d6503c202ac3888d9f017e011c377809d005200b473f88f10b2a1c9407b8319062a3bec5968d53071a0e9c2958b05161a084c1348db31ebe05c40a4865301d900b601c80f700122ccc501802d0a0a0da41b688a30c4e2e545a44029961600a45978e7f16662cb4149803d02fe2c34519803900120e34663892319ba011c3888d9f017e37842ca87290dde027459683151df63aec5988b051da22ccc5018d53003e2dd47a5800305f216c430b839f04ee3d7c2718303008500f60148b2f071a39fc663892319ba011c38880391b3e02fc6f085950e522cb40048319062601ac18a8efb1662273c75d8b050c8a23945998a33161a016c0b98f5f060600f446883bf07a627144ff841b01b21d9c06d829f00a2126c46a8b27009d00f67688029165e0e3473f8cc71246337402387110072367c05f8de10b2a1ca475d86ef013a35940f08b33146602ac30b849300120c5477d8b2d160a2cc4586805b02e63d7c7a5839f060614fc5538319062601ac5d38357045e291455d837d021614a43b38231007a3d2c0048b2f062a2bf473f8cc70e2200e46cf80bf1246337402386ef013a35940f08b33146602ac30b8d5310ba2a9c77d89cf0c8a2c044728a030b22118c22f8455138a22f4366831112760edc13182791cd20d940b681cf043900f60268379093a174439c8986805304a41498b0b166204a41018b330bfe00b432289ef0012158c0fc8ebb160a0a1421d8029007a0da41b680791ebe14fc02680f2807b1914598812904062ccc2ff802d003e27bc58281391ebe00f2016cadd11561412004c009160a2cd2004cb0b001200b45998b2d1466007a016c05900722cb40fc8de1005a14ac0048a6d14122ccc66387111b3e02fc6b2808501ee2a9c51986ef0b2a0e341058d5308ba027477d829304aa15b418e8ba51b66028c7af8f4b0e72) (q (ReplayFast.packedGroup 6 0x1f0c13f8a890b8e2bbc43185fb0ffa0f5c3ef81790d1e1734168407b966201ec0308b3116662a643738a07009901ee262803b125a05640308b3315b60134539839c80f32ccc3738a99140e0184026407589ce0c8a02ccb2f166a1574030818900b208142a7879104fe198443189ef0b9e011c46c8aab151604d202ccb35165e018446c81890aba149c02c406f965e173c4f788e512521b2444e8132808b0c5c26281890076274459a824b0536113c2ae84bf099e0e941ef84db083a02644858251167e0d6422a892f02620114441406b80d62cc459a8189074e014a035cb3311222b6c1bd803b098a24b40ac8a970a2d019675d87bb11123aec59888430e2e28042c74043966a07e402183b307ed0166597805915ba27bc3d482e280b32cbc555885d0f3e173c0778b2911d1014e2ae863903f21f12024cb35074e13b46bb8d7903be08cc445852b12de07942248666808f27bc48a4043966a14ac0fc8832807f158c5828b348073213c25c40359036290c1208252805b1bfc5978aab10ba2b744f785f305c6187c3d487f6804f00b40138b32805b01fc0048b0b166222c400e8035112d009e016807f001228e40134035966600740ae8b2f053a217442580090aca0c7c37f8aed154e1bcc50184510c6a27742f587ac805b002403f855d03d600bc159801d13da19140b78b3315fa2a9c501800900fe15740f5802d160a14c45d984c50b120c5c43187ad0f0a088444f89f7158a2ba456f88c301e200cc30489d30e160d3c31282ef13e2208435e402f96161922016c01d0b1219144f6807f0a5600242ae81eb154e0ebc178820b0a422a0c0b78b3310ba2ecc014c9f709e1009e3798aa7003a2c0437f8afd1406203c57686350e4629a4325891f04f2295c27c827b13ba20ac305861d0fde18f442784ae803b00745828b34803b158c00e81f916162cb2012ca1b140a205200ec01d00122c2c458401d804a00743228b3300120b5c5018195004e2cbc18b84dd005a007401282d70012009c59784dd07320c5c0ca8b011666280c32289cf16162c5c57e8301005e0e9c51c803508fa11fc2558b0500521e8c1ab89f9159e25644b286091452231c55086af11ee0864532890a806b0e9c16b8b05102900be012801d004e2cbc0048b33139e191458b87f5062e137416b8195140600bc23f8473160a00a44fc87850442176401a83b912820f4c304804910ce29ec059403580122ccc50182f515de2632017c00905ae06545978b0b06022ccc57e89cf0c8a2c5c3fa84dd07320c5c5808a031532226c25f89f903a2130c2d78165107e2c1450c85250b72242c12289d90a1e17442f38687155e1b744aa895f133900b6598852b074e00b42558b05098e0d5c017810902220b9a017c03508c600e45988b2f073201d402f83eb07020864585802e80732a7c0248867172900d6598828f001228e450186ff10ba2a9c1a2402d96620e9c2958009165e0c5c26e833f0732065440a84bf05522c1c26084c30602242c59f825113b211542238049071e00b2017ca650602242a016c96b02a20a5a014c00908fe11f45998afd024a1fd44e78b0114062a6416b8645022216bc0b28191054a20fc24f808113c200a44f2850f0bce056436e8225084e17642bc4029939e1fd4088816516662a6432282090c12097c4aa89570df1009e00482d716022ccc501864513de2a9414680271666280c54c86450012273c58b84f7007211cc44d4027966228e404f828f06c6170421585bb10a2259c3b9857314961fcc477816515fa051c0434025961600740138b05004a002425884bb08fe2cbc0048181098a19240e181cb0a3e2764019833d07a608441ab8256804b2ccc582800908e6286c0c084c50c8a27bc46c8aa5013e0a340128aef098e2cc409482931616244432482cd10c61e144608a8b14e6179c0ac86d9035e065c2704027803a2ccc5828a190a562cc44e7800908a62cbc55289ef0c8a280c029802515de21b41034025851a17042158857059900763228025166214ac1d3801d004e2c1428d8aef001211cc50d80a5165e0c5c42e86ff154e1c7c3ef84b1172a0b542e888671179009e0128b31074e14ac4c5401d961600945998009166214ac1358b2d14720a4c0138a1b031213141d386ff036212ec2588b050796146c577853b172a056c3918a5f00b2007401a81d913b200bc14b402780122cc41d38b051535009601383b9128200940528b2f139e191458b885d0dfe00a401289cf0c8a2c5c42e86ff1666226c55384970b8627e2014c009062e2a9c38f87df0c1212c41f48078804f00944e7864510ba1bfc58b8b3300122a64501871f00de0fa442988050bb214bc17a8aef005100965858b2d00122ccc01683a7128206c41e88f5f071a331c4918cdd008e1c4449a8027162211946f0809d072a273c0458aa71d760ef41df818d07723bec2628d531b6635942c88f4b1da2280c03d803f1cfe2c3c6cf80a3083201ac3298493094a0e7c76c8759130a2a4c46d8b050086140c44d88b51432092401284db0a5214441e48f7510f609b451687570696075c0d9402d961600245998027005a2cb46f08911160a010e0048b33143611cc0218317154e331c4918cdd008e1c4449a80271622119404e8395052636cc37f807b161e0214032852b111609ac577853b172a076402c8a5080cb) (ReplayFast.packedGroup 6 0x195c2b889e680b3009444b801c80a707e400d855d00c1008e00d805900ce2cbc56e8023074e1ce40294067804e03da02cc01b14f62a0402c801b161607e42ae89270186169c4834059965e236400e88110b8a191402c8a390ee60bca02cc8a713de28e4558401b80120164598807d0a562c2c033805916622c1401f8b0b001207e414a82850176030c00d406780ea03241d9869e80372cbc4f782850cc2280c46c8719033e173c172801b098e218c57783630265016602c8025165e236449c4061965e01d42088adc80b3018454c84cd00b2002401f8b0b05ca070c530405994e20162030ca03127624fc59788d900c101960be835c80c32aac26f40259616009406281f90abe15a42d5846d10c602941ba8b2f155623644f789c301d100de55588d9151d00ce03881ff045a14941b3826e8053218c42c846c804b157c0528009003a00cc0148b31004e03dc01b8b33075e00940fc82f1005e0f4455388631766013403087ad0cc20ca201bc6a50c3627c2014c027006603dc0fc8b33003a0024052855f00ca00dc57180670cc201ec01783d110c602ac014407b814a0074352861b13e1019e00e80a500ce1a9430d89f080cf007401b8ae300ca009c01980f700122ccc052855f07a22a9c1948bb3011100de004801d166600cc01380f700ca02ac2af81f9005e218c55380370e3e021c1e88b0b12221d3c04b80ac806f157c00481f9004e00cc07b802f10c60f44052801d16660194055807b1616198448887ad0e9e11c41f9806705de02b430686b5013e029400e855f001207e4013802f10c619843d68b0b052613140c483c707861d740a985d9006e08ac0bb409f90261b4203dc00916660074194806100f61ccc04f86b6815b2ccc00e804d15d902ae4fd83d0813f24cc107406594062cca019c55f006603540048b0b065100ce1dc801d015600240ca855f03f22c1418f89c100662ccc00484dd015e280c032855f03f22c14004874f08fa11fc3d14065813e157c0fc8009032a19140558b33003a02945858a990dc602b406b85a7102613dc2d782a500c900ce058847d08fe169c4f08033016a14ac2208ad907f210f205ac009032a157c32287f5015902c600e8b3314062cbc4538933139e27b43a7851510262a9404f8aef0246033c3c286f514a902be00481950066169c5a5406580ca0a1a056c01d1266273c599849f0b5e045c0db40ab960a00240fc831f0abe2cc41d7852b08822b6454f80d7087a0fe400e40a5814a002458588b081532d644ff815312ed029606881f90abe1b4c22d844506362c2c20d40a3963620da019c0d70ab60a4c19080330a8e06fc2eb409f8212025a034c4cd152e2a6401d8068813339a41c682370e51015e02b840080d30d441e6815700d206b411640979662007449989cf1666044c08a81b6812b2c2c596407b9666280c00e89fb0c860184178807b0099024e00e8aed0952200c3218061166627b403d83910f0a1e841488a2681130184026407b803a216419c406590c6299a030c01d0c862932013cb0b165a009a026c9f3003901265018b46808b002c5858b2c806b107c01a403d912a21244e385ee806b22247688034801700f40228375001501165828b34807b2c2c01e800b008a1ce438e4045965e018455588dc807b2c1459a400b960a002a01ac065021e0062016c55d0a4e1b4c4a6400b96162ccc030800b007e203c151864510ba01ec59a8aa7140615ec3ee8095023e2b2c18e847b0b5a00d2005c07b013203040618979007e01ec59a83a70f9637840308d65005a337450a800b166a01ec1d3803d068e02743e880451666191404c808b1cfe3d7c044809301823d2c2c8809701ce0e346a9882f0a923b44125803b053619d42278db317f2012450186ff154e191442e8adb139e1844026888712762d845c2876d0c121b5c11c84150402118c577887280933af402d8b4d02ce01245078a0904762d0a045cadd0e6e022a04cc061005a024c42e8b3300f62cd404c8097041a094c313803f090e222a04cc03f093a2cd2049c64510ba2cbc27a88d913de2ca43b78961117e19cc0bd8828805b018459a807b05362ccc57e80bb005a024c04b8b3500f60a6c05d844f00760c9c082807d01f1025e501844f13fe2da42fa402d965e236455588dd0e720c9c1598b010059025605d803f09a215ea049c20d0171022e03a8a030dfe2a9c42e85cf16522584023811d0eee04b4357407590ba2cbc594807480e701cc129810101f102260228a331665021e3c387d2810b09fc0c186c081030efc0f7407f873e3aec30b8653094a037203dc06116662cc4026848e80f3061c0a6405b9df61ca430b84931086016a03acb2f15ba27bc057406b9da23aec77d86171112124c00c805b873e069a02ccb2f1556237200cced11d762cc44218717003219aa022cb35008a11f423f855d097a07e44cc4045966a01642ae8045040a2a1a022c0450af501660228b350aba2cc44998059062e016c14d84c50312260c25f815911760bbc5998adb14e6145a02dcb3116662b6c3738a99073a01840264059965e011459a855d126e0ca2022c07b166a0e9c02c83a516660184022855d12d2280c035819b15f21f0c2e38aef10ba0eac02d406b80c201ac02c807b008a2cd42ae83a712d20e945998a03154e2a6438f86ff0f6e01d403c82ff0a1a))) (q (q (ReplayFast.packedGroup 6 0x1ec5828b35004a2c2c14a803f0aea030406180591666008c0148afd16022fe401d86b9003623441d383d3001e2cc40a9870d006624c41c280211cd2272c44983490c12001c2cf40219af235dc03d802f000a2c1459a802516022bf414a803f161615d4061805901822ccc00d88d1074e0f4c0a98033004211ac4358efb1e963b445048a0f0d7e3aec6f08b130016367c184808d19ba141c2ca86ef013a2fe40078b0f0b620e7c73f83bd00460e3443f8b71078a210c5498193011e28b43b3816b1db236cc0fe4033966221dc6bc8d77017a00bc14a800b03c621244fa888f0bb200f44e787e280371ae4017803b000a01ec5828b3516160a5401f85750182016459980230016280c00d802100ba21242ec852b1662223c5c7830d07c5006e01f802f000a01ec5828b35052a2c2c2ba80c301822ccc5018d791aee1e5435c879b004609fc431808d00522bf4580800b1412078c23583cd1262011c00d8a710e6e1cbc3b0813d136226dc4f28895006605640a98217133211bc177806314b6167a019c9a116621acc3a0859d10d2050c350401b805e001403d8b05166a0a5458581e3141200fc2ba80c11666008c1e68bf91aee006c0d58153133211bc17484290cc5006e0178005166625dc3f4400580f6061c02c802f052a002c01f8a09141e35dc5828b35161622140ef818303421ce41e9887706ae00140c48b05166a00bc0058d770342268475d80590306221439c8025161637845fc8efb1412283c35f8ed11626367c184803f017603042d68cdd166611e4283801b1ebe1bbc2ca838d08520274734895302060f145b88e7f15b90016236803700e21b4c0368593045a078c002893102ee00cc03a827501c6039406980510096013c56e8378806f01640c38189160a2cd40c187391aee06940d08bf9005e00fc504821b00f22ccc23c801b14060bec21480671aee35e40f281df005e0a54005802100ee06ec424822d006e01bc02b406783c60f34033407b83f2013202cc02f052a002c5828b3503f201645828b35004a225a02ccb31089e0e9c02c407988de008c599406396620f3c3a14015831200bc2628063002a16b2017c009150200ba026cb05166900be582801d15da221437f803f0012009c07b8aa710ee06245998b3503f21a6c01789dd009a025a03ac2c504de09cc164406f95de2d9202ec021109228bc02e899b15de14fc4c640378a52149401b406785d2198a026cb3300120c5c59a8a03154e0f44125801d03be35e46bb81e5109a21dc504804d0476078c1e686ff14962d5416e88a714be0bb407284db0701018637f885d0c321fba02ccb310a5601f429a83db014e01740f1404983ea2cd42ae852b08fe0e9c22b40418182008a01bc455154500ae00a8b0b165900560088015160a2cd42d38189004a00fc00b833b166200ac53d8a8116162a2c53986eb10c62cd400880150b4e005c19d8b3103f20624262803b16660fc401184dd07a61a2444d8a8905de145c3438a3f03820c32015c01d112d0036006801510b500a6330882d0ae9003e14a802303f200a458582850186003c2d38452801f07e40128023001e23f401488ff140600ac029829516160a1406189c50e162bf458088a3120200dc50185f1031618ec13f8863125500de0bf82e510c6246c34b80370c3e09e201bca8f099a00ec484806305de05842d683d31302026c409402b83f202ec58589268053003c011890103f200a405d8411014500a6011800f11fe2c1458588a3120223f40fc8029011611e4030400f809200740fc8b0b0056003c0088078805707e4024801d00ce00ac01b8aab0b9e2c2c0148b0513de022c020876708f20f5459889ff01521cd402c892b04f101860fc841b13fe0534330805908f61a5c167861f169d00a633086590cba00a420d800108d100de012802b13de012400e829503f2014c4e28b0516022c2c57e82850186280c0308767154a00dc1724061852a07e414280c31406014c4f789071662271c5528061002e063c20e8863123602cc0324061908e02cc52b872a806f218c037402b8092007405d8067052a07e40118b0515561044585871b08da0af41578075143600ac01b8b950bd2133401d841b077a026c28d835700c101d6024801d03f22c2c05d8b0514062e540e9851480cf06240338049003a0a540fc8b0b0aea22644e7406f923602ca033cb31147207e4147866c80c314a41a94037852a15d439c8036809301840fc804900120a54576866d126e2c2c02081870ae901260308b310012031c0248aa5140607e44f48b0b160a249c061866105ca01942c585c50d5d01265528aed03f224dc0248b1b0b562002030c0610cc220b41944061804a1f9c5988a390741008e00d8023161622c202cc86310b209fa029c6610cbe249a011cb05165e006c0118b3100a6016450d847308fa11fc2d38061003a2cc449989cf0c8a27bc1468117085e06da02cc05303f2006c0ca802316622cbc4f7855d16160164493827f01861984431889b00ce280c4238b0114e62bf40b4891b0199019e597801b00462cc40298b0b0aba06540fc8059124e198413f88631136030c4f78b0114062a945398afd1236179c34380b302b20bbc16e832d0fea019c25a81c70d8e0c1a033c4c500de12fa030c5ff03f206542ae8295133216b4141828b0446065419185d1037e) (ReplayFast.packedGroup 6 0x1c8c16a800d14b2143c0a0800f13ca018434e880d028a26d44de82290b3900465968295065200ec2fa80c1018613140dc8002801f2c2c596829508c200b405084b706490036043866c801707e45858b2c8013000401f801d00122cc40088b0b165a0a540fc804913f900260008007062e00742a884dd007e2ccc5858b2d116e07e40ca80130062014c006827f06022a642d3871f154e280c0e5804b1136149434a88630dfe258402385cf0f0204b427b4007807e000400e8b0b16662cb40208328800b14fc01f801d16662c2c0428bf9165a01bc02c8295166200045018aa708e6019c5398a8b00ba0064569804b11360efc431800f0a52008c4a6830309ae0c5c4cc8a9111d60e1c48984c104ce280c1f4883709ee174411d802e80070f4c0274001809a00045858b2c80032ccc002800900020304585803f03ed0006002800300662cbc519817f001200ec5018aa7161600043af81c304c1000656a800104f21b2c01f89d103860b92002c00b1b3e3594184802503f2002414a8005000600cc37f804516663d2c51980071aa61ce439787370e6609e414c825f1bc2000433f8af10b2a3b44377809d002e002414a808c802f337442e806b105e015401f80291332005c2c04003966600fc519803d004a07e40048295008a24fc1188033165e2a9c0018b0b0886272c39c85ab0052182437580c3003e072c0e681c311aa1d7c5c8401f9656011400d8d9f1466354c14c80bf007e00f40fc8aa70006110c2088cdd049a1bbc04e8033004e165430f893f00120a5439c8029004a272c30489e508c616ac0618b0b0dd621745808afd165e08c40218f4b071a3bec0028ed101ea03f473f86ff1aca20bc02a801707a6086c17d806f04863d7c6d9801f1d7608a414787ef0e462024287401f91e23d2c02283c500ee124c2a480ff00f5005e54b8aa708862cbc1c68a330b22009400482951cfe01144ad868b02a60cd41a483411d76020452d82390b3e005c597838b13b22bfc39c87e8802f0c0c3358f5f00b5000e595800900662cbc1188043007a28cc7a5838d007e011400d8d9f1aa60a6405f85911406009477d81f9000a3b4473f8e69013200d400480991cd23d2c01d8037071a367c6a98299017e009477d81f9052a011401884d5003e0194009817f19ba000c12686ef013a2dc4209839f00fe2a4c42183c51d7614ac227868b0136076400b8a9d06a900d66b2800715e21ce420885ab0dde3374061809d105e2dc402a8889167204ac01a839f152601e403f80970ece015c75d81ed094a36cc0364043808a01cc44b403d96162cb2019c0330e3e23640318b3280672ccc0048b0b165a21740fc803f008a17fc0198411165209e2019c0330fd20b9426681c314c100ce5858b2d1666001e5538443162a00945808aa70dfe217459987e9001239a411b8a8d165e0e3473f87291466280c0448d9f1aca0c240028d5305322bc43778b15010a3bec585803f1bc202745b8803d00122ccc5198a03154e1b2c4ad85ad161600fc0448045162a1bfc42e8a8d165e20dc2e880331cfe39a46cf8d65061200146a9829915e21bbc6f0809d16e208dc1c687290fd22a543be88351e962c0477d85db0da63374417805511122ce4205839f000e225a01ec313071a2ccc54a86cb0efa011458a8f4b00120a542ed83bd00de00f47688413073e01fc5498843078a3aec295807d014a2e3422782eb07c100f602280091266032c5aa85f9047628945118b5f00d21c2c2278576800f2ccc2c88f4b1da2001c549807900fe28b40218ed91d7600f2035c0891b3e35941848005166628cc6a9829915e21bbc6f0809d0b2a39a44a98045162a02142c88f4b014e153437f8aa710ba002414a87390e5e09e412f8ab300021c840418735110e39fc01f8a71011a053466e868b02a620bc0408055047201ac7af8a4108f6226c343408583f2284a040c71f0e72282a039c02516162cb2036ced90145018e55285f0808b0204036803f00120114598868b0022018c585899880db07e45858b2c80c7013401f8009008a2cc4227852b00221a2c5858b2d030e0f3c4b68b2d03f2023c2d683ed04a6106a017cb2f062e00ba028c2a102a626e200bc31300360c64227807d0a560a84345822708de0f3c028808b00da120424182c716162cb4042809f0122034c0398235170e0b12008c011002e018a053c0fb01ea0482009c55709ca0e62006c013001a2cb2052c2950016267a051c04503a901ce05b8072806700ec019401980322cb2016c02d165902160428b2c813f216c5964029807e00a2046cb0b0119026e582833a812f2c144bc404f83f2013a024cb05009102565828638811f2c14445408b876a2c143b5408980161dc2043c8ff12021dd2013c595161d002e0058026808b01140134065960a0192040cb05166901fe582808e80f72c1403f405b960a016a035cb0500d5010e582804280f32c140c94077960a040a03acb05079501c658282f480df2c1423c406d960a20ca033cb050a5d0176582853280b32c142634057960a211a028cb050cb5013e582840e80972c1450c403d894a222456e8e7e806f1554153403388de27fc4eb402f879a2762010c0c10101006e022802680330a2413f81990b5900560128094800f107c00c4005800a00bc14a803f00f62c2c2ba80070d720052003c02f000a)) (q (ReplayFast.packedGroup 3 0x1e14038853f07f2024c1bb8b2d14360252007c00900062074322400d802a000c44b400b800607ec0f888028013000458588b0800f2cc403e83a70002000c598805f0a560fbc038400593da05ba001cb0b0006000401f801d165a07e40c4805100560532001c85d000e00fc0008005003a2c2c59680210a861c04001400780120074585803f000a1c7c553877d0f162ccc000854314062a640084003965a0ca40c280c30005001601f800100122c2c38f8b3314062a9c54c801d0dfe1df43c5800515de0042002c009000a2a9c38f800700021bfc3be8789106e174401c801d16162cb414a8b3314062c0457e800b0036) (ReplayFast.packedGroup 1 0x2680090002000c599800d166214ac03a83a710ba003c59783170dfe19145928a670ba200140068085000d0016002800b15da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800800000000808000a000000000000010008020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800800000000808000a000000000000010008020000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800800000000808000a000000000000010008020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 87, 100, 157, 159, 175, 183, 219, 231, 235, 251] 0x80008800800000000808000a000000000000010008020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
