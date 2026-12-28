import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12a824)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xa212423809) (leaf 0x157ea8290)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11fe38270)) (leaf 0x1a233c4784f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10760740c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xfb5ef3dc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1686c929a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12f65727a)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13583a)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xb215c2a849) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1448d8)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 24 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 52 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c8a8)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x160eba296)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13b846)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x10d613424)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1578fe)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x141e7c284)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1308b0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1508f0)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13666527e)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde19c2782f) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x117e2826c)) (leaf 0x1b633c668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1468dc)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 50 4 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 26 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12b826)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a844)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe619c31843) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10a60d418)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xb615429813) (leaf 0x184f022aa)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13de744e6)) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xfedf625e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x16c6d129c)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13365f4bc)) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x114e22442)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b61742d81b) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14be9028a)) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 25 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 22 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 28 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xf75e725a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14c8e8)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13c8c8)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x110619268)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2bb)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x144e82502)) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x103e00260)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1776e72a2)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1386694d0)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11be3026e)) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x15369f28e)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(start h 5 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 23 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 30 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xeddd4254)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xd212422809) (leaf 0x15aeae292)) (leaf 0x1ee3d4798d3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x121e3c272)) (leaf 0x1de33c6388f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10960b414)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xae15429813) (leaf 0x1816fb2a8)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x141852)) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xfcdf225c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1696cb594)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x113e2043e)) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642b849) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14968b514)) (leaf 0x1d239c72869)) (.fork (leaf 0x19226444809) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 17 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 21 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 52 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xf55e3258)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x161ebc576)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12964b276)) (leaf 0x1b635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e615428)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2b3)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x142e7e284)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x102dfe260)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x151872)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1378be)) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x150e9a28c)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0xe6dc638a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 19 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xf15db256)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15eeb6294)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x125643484)) (leaf 0x1c234467851)) (.fork (leaf 0xee1a433863) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10c611266)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1568fc)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1428d4)) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xffdf825e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x16f6d729e)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1346614c0)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1368bc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x14ce92522)) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 18 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 26 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 22 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 54 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 44 6 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xf95eb25a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1656c3584)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12d653278)) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11161b268)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x145e84506)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x105e04406)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a6ed2a4)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13a66d280)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11de34270)) (leaf 0x1d636c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1488e0)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 27 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xecdd2254)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x159eac292)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1398c2)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x108e0a264)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x154878)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13be70280)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xfbdf03de)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x168eca592)) (leaf 0x2023f47a8bd))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13065927a)) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11361f26a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x148e8a288)) (leaf 0x1d239c728c9)) (.fork (leaf 0x19224444809) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 17 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 48 4 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 52 6 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 28 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xf45e1258)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1616bb574)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x128649276)) (leaf 0x1b6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x10de14426)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18c7112ae)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1025fd260)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1736df2a0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x136e664ca)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x118e2a26c)) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14fe9828c)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2644a893) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 19 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 45 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf05d9256)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x15e6b5294)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x124e42274)) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10ae0e41a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe615429813) (leaf 0x185703604)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13ee76282)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc33857) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xff5f725e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x14f86e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x133e604be)) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x115623444)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14c691520)) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 40 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 22 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 28 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xf85e925a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x164ec2582)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12c651278)) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x110e1a268)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2bf)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x145683504)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x20220438841) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x105603262)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x152874)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1408d0)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec39833) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x138840)) (leaf 0x1b633c6588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1546a128e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 51 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xee5d53a8)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xd214424809) (leaf 0x14a864)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x122e3e272)) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x109e0c416)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xb615429843) (leaf 0x15587a)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13d673282)) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee1cc33857) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12f8ae)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14e8ec)) (leaf 0x2023fc78881))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b43584d) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x114621440)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x149e8c516)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 17 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 32 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 28 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12d82a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1626bd578)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12a64d276)) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1348b8)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2b7)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1438d6)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1035ff260)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x137e684ce)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11ae2e26e)) (leaf 0x1d63346588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1478de)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf25dd256)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xd613425843) (leaf 0x14b866)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x126645274)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x10ce12422)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x188f0a2ac)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14167b284)) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1005f93f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1706d929e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11762726c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14d693524)) (leaf 0x1d632c5586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 18 7 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 26 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 22 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 29 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 44 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xfadee25c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x165ec4586)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13d84a)) (leaf 0x1b235469855)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x111e1c268)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x146685508)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x18624c41803) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x106e06262)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x153876)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13ae6e280)) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11ee36270)) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x156ea6290)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 27 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12a8a4)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1498e2)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x139842)) (leaf 0x1be33c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1328b4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xfbdf025c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x168eca29a)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12fe5827a)) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1358ba)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21642b855) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x148689288)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15224444809) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 52 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xf3de0258)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1616bb296)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13b8c6)) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10de14266)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18bf102ae)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x141e7c4f6)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x101dfc260)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x172ede2a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x136e6627e)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11862926c)) (leaf 0x1d633c668cb)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x14f69728c)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 19 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 26 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 45 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x12b8a6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15deb4566)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a8c4)) (leaf 0x1c2344678cd)) (.fork (leaf 0xe619c31823) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10ae0e264)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1857032aa)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e675282)) (leaf 0x2023846f8a1)) (.fork (leaf 0xee19c2b837) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xfedf63ea)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde14427847) (leaf 0x16ced229c)) (leaf 0x2023f470881))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x133e6027c)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11562326a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14c69128a)) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 25 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 40 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 22 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf7de825a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x164ec2298)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12be50278)) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433849) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x110619430)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2bd)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x145683286)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1318b2)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1776e75cc)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x140850)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39863) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11c63126e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x153ea028e)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(start h 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 30 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xee5d5254)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb214424809) (leaf 0x15b6af292)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12263d272)) (leaf 0x1de37c6784f)) (.fork (leaf 0xe61ac33863) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x109e0c264)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x181efc2a8)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1418d2)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xfcdf23e2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14e86c)) (leaf 0x2023fc7e881))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e8cc)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11462126a)) (leaf 0x1ca31461845)) (.fork (leaf 0xf21642b849) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x149e8c288)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1922a444809) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 17 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 32 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf5de4258)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1626bd296)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x129e4c276)) (leaf 0x1e6354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x134838)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2b5)) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x102dfe3fa)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1518f2)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x137e6827e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11a62d26e)) (leaf 0x1b63346588b)) (.fork (leaf 0xba1542681d) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14785e)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(start h 2 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xf1ddc256)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xb613425843) (leaf 0x15eeb656a)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x125e44274)) (leaf 0x1e234467851)) (.fork (leaf 0x1ce1a433863) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x10ce12266)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1887092ac)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x140e7a284)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xffdf83ee)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x16fed829e)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x134e6227c)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116e2626c)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x14d69328a)) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 18 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 26 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 22 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 29 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12e8ac)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x165ec4298)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12de54278)) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11161b434)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x146685286)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x106605262)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17aeee2a4)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11e635270)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1566a5290)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 27 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xed5d3254)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a6ad292)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12163b272)) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021842c851) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10960b264)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1548f8)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xfc5f13e0)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1696cb29a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x130e5a27a)) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x113e2026a)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14968b288)) (leaf 0x1d239c728a9)) (.fork (leaf 0x15226444809) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 21 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xf4de2258)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x161ebc296)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x128e4a276)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10e615266)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18ff1862e)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1025fd3f8)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x173ee02a0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13766727e)) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13783e)) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x15069928c)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 19 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 45 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xf0dda256)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15e6b5568)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x125643274)) (leaf 0x1a233c66851)) (.fork (leaf 0xe61ac31823) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1338b6)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15687c)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13f677282)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xff5f73ec)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14f8ee)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13466127c)) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc2782f) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13683c)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14ce9228a)) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 18 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 22 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf8dea25a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1656c3298)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12ce52278)) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x110e1a432)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x63e)) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x145e84286)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x105e04262)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1528f4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x139e6c280)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31833) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1388c0)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x148860)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(finish h)⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xeedd63aa)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd216424809) (leaf 0x15d6b3294)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12363f272)) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x10a60d264)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1558fa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x13de74282)) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xfe5f525e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x16bed029c)) (leaf 0x2023fc70881))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13365f27c)) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b42682d) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x114e2226a)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b21642a849) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14585a)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 17 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 25 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 22 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 53 5 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12d8aa)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14c868)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13c848)) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10fe18268)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2b9)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x144e82286)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1035ff3fc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x176ee65ca)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13866927e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b62f26e)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x152e9e28e)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12c828)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x14b8e6)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x126e46274)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10d613266)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x15787e)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14167b4f4)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x130830)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x150870)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13f8ce)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11762744c)) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1742d855) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x14685c)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 26 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xfb5ef25c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14d86a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13d8ca)) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x111e1c436)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642b855) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x144858)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18628c41803) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x107607262)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1538f6)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13ae6e4da)) (leaf 0x1c237c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11f637270)) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1576a7290)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21da631c8ab033622b2630c42f0862310262fc5890ac131763688426984718bc6114c5b87ca305a62cc12b0d46049262bc5b70dce16ea62ac36104e1314e22684469707297c5c18a60989715c46254c51937e0b1c4e04c4f932e26a2626c9f7170227e2622ca811889312e2708c1c9893128432f4c4786be09ba5c2cb85151531165c28a889887170c2e0866e988318cc315866e987f16e43304c3d8cbe1aac0d74c3b8cba12c42064c398c6612fc3244c378b72198261ac4670bc530ce200842298630d7c1384c2f86be04925c2ca85170a2a1a616c5710b1a309a615c571183930a6247848d16d1309e274855c983f14dc60f4c258806108a611c6370cdd3086245848916d1307e29a8b68983b16242ae4c1b8a2614543374c19835e197a60bc53b09160f8a60ac32b0d760cb2609c53916d1304613986b904dd303e10c821316cd303606e835b02412fde1118bf6981703741924c098c461832603c2c505822daa602c2c307120ad2601c6630c2e18ac600c60f0cc52ffe207865c97f7152c5fd4bfd8ad6158c3374bfb8a9a2db25fcc4130cb92fde10e8b6697eb02d405b8b6a97e7147c2918b6897e30a8414f8b6697df0a441468b6697db01740564beb85fa0c145f4c51d0abd2f9e13c827d16d52f965538ab697372e6c4874be3973624325f0cb9b12152f7e5cd890897bb2e6c4834b49969220aa5edcb4910512f665a4882697af2d244124bd59692208a5c7cb8f10392f4e5c7881a97a32e3c40c4bcf971e205a5e6cb8f10292e4e5c987fe97972e4c3fe4bc997261fea5e3cb930ff12f165c987f697872ea43f74b9997321e7a5e0cb990f392efe5cc879a977b2e643cc4ba5974a1dfa5cfcb9f0edd2eee5cf876c97432e843b04b9597421d7a5c8c75117222e543a14bb997221cfa5dbc55b0dde157a5dac5310b0215625d9c29b16cd2ec61ac8baf83f609aa5d6c43b087a19ba579caf316cd2e2e5b883ed0a520f8a5c6c92103fa248a5cdc90316ea24125cbc77700d21de25c9c7f316e61fd25c7c81101be204a5cec8010d3e200a5d1c82d021620ba5a4c81f16f620825d5c7df0fba1ed434c87b697531e8c5d48ba717321f645d5878f0f3e1ebc5d48b99174a1f645d587db0f861f143da87b70f561e745a4878c97571f2c3c286950f0d2ea65d48bab17321e845d3879317461e0c5cf8775173a2e3c5c98b9717362e345c58ab515661c125c5cb8b0e252e365c6872097372e6c3954b97972e1ce25c9cb930e912e3e5c78758973b2e743b34bab8f461eca5d4cb99174e2e943e387c90f6a1edc3d187af0f3e1e445a4c77f0eee1a3c3bc4b9197221cb45b7872e97232e443984b998f2a2de43cb4ba7974a2e8c3c04ba5974a2e9c5cc8b9517221d4c3aa874d0e821d0c39e873116921cba5d3cba10ec52e965cf877097472e8c5d08b9d0ec92e8e5cf877297431d6c5bb875c973f1da45b8876a973b2e3c5cc8756971f2e4c5c7874697272e5c5c98736972f2e6c5cb872897372e6c5ce8ab315621c0a5cecb8b0e212e6e5c6871e97332e3c5ca8744971f2e4c5c7873497272e5c5c98726972f2e5c5cc8ab1155e1c025cccb8b0e1d2e5e5c6871c972b2e3c5c88732971f2e4c5c7872497272e4c5ca8aaf155a1bfa5cacb8b0e192e4e5c6871a97232e3c3918b9117262aac55486fa97272e2c3844b91971a1c5a5c7cb8f17222ab455586fc97232e2c3854b8f8e322e3632c8714971719543834b8980121b340054b8780121b2c0054b8580121b240054b8380121b1c0054b8180121b140054b7f80121acc0054b7d800a19fc0034b7b800a19f40034b79800a19ec0034b77800a19e40034b75800219dc0014b73800219d40014b71800219cc0014b6f800219c40014b6d8cb6195c3354b6b8cb219543344b698cae196c3334b678caa19643324b658016194c0044b63801619440044b618016193c0044b5f801619340044b5d8016192c0044b5b8c8a002a5acc64300152d5e2c9800a96ab117c0034b5388ba001a5a8c44500052d3e1ff8006969b0f840034b4b879e000a5a4c3cd00052d1e00383cb00092d1600383c900092d0e00383c700092d0600383c500092cfe00383c300092cf600383c100092cee00183bf00012ce600183bd00012cde00183bb00012cd600183b900012cce00183b700012cc600483b500152cbe1d88008965b0eb40044b2b87360022594c39900112c9e1b58008964b0c1c0044b23841e0012590c20d00092c7e1058004963b08240024b1b840e001258cc20500092c5e1018004962b08040024b1383fe0012588c1e300012c3e0f08000961b077c0004b0b83b60022584c1d900112c1e0788004960b03bc0024b0381da0012580c0eb00092bfe074800495fb039c0024afb81ca001257cc0e300092bde070800495eb032c0004af381920002578c0c700012bbe042800495db020c0024aeb81020012574c07f00092b9e03e800495cb01ec0024ae380f20012570c07700092b7e02c800095bb01540024adb80a6001256cc05100092b5e027800495ab01340024ad380960012568c02500012b3e0028023000d2b360028021000d2b2e002801f000d2b26002801d000d2b1e002801b000d2b160028019000d2b0e000801700052b06000801500052afe000801300052af6000801100052aee000800f00052ae6000800d0005) (ReplayFast.packedGroup 6 0x2e965398ba49ae729c45d24cf394de33ca6b8ca6d19e52e0e5248b829adf291c5c14ccb948a332a661ca4319952ee65208bb8972b27a45ca4bbb93ce2eea626c9e5189a330c4f84c4d989a27f26b6c99b1ad726346b4c97719cb25845c6ccc512992f1e48f8bc6979f24745e74bd192362f42663c91717b133165ee8cc5198e24545c68924998f331c4994cc5998a25025cdc8e517352f8e4718be297c323845f04cc991ba2f7a5eecd6717ba332446d8ce511d5332666488f89acf23146b2c8af1ac722646b0c8851abf21d46aec863178b213c5e6cba310792f563f18cb6974733045d18bd5179a20143f08bc497472e8c4184cc18f9a32fe3d287b8977b1cf45de4ba78e762ef25f2cbe5174e32fc54e4ba7974e2a925f2cbe5198232fc54d4cc1974e2a8a5c1cb8314ba33045294b839706299a665cccb14b633045284ccb970629925dccbb914b233045274bb99706298a5cacb95198627d25cacc4d14012eee5dd8cc313e52eee62689fe972f2e5c66189ee972f31344fd4bc7978e2e5c5c6892c972f331c49d4bc7998a25225e7cbcf178e2e344954bc7998e24e25e7ccc5128d2f465e88bcf171a24a25e7ccc7126d2f46662894497b32f645e88b8d124d2f46663893497b333144a14b9b97362f6467288f297b333244804be397c62f6467288f097b3332447f4be197c22f6467288ee97b3332447e4bdf97be2f6467288ec97b3332447d4bd797ae2f645e4880917a12f5e5d18834996f32dc5eb8bcf178e201a65bcba310652ef65de8cb7172e2eec5ca8bb91995356e5ba84ef09ae13126accb7107ce0f8a6abc3630bc5355624d865e995f2dbc6574c5396e6314a64dcc9b0cc530e65b883e2982f2dc460b4b89971230e26a9c6630c3e18326a8c2b70d760ae2570cae115da0ad26a7c2bb0d260ad26a6c1170d3a04626a5c6630d5e0de26a4c49f0cbd2de65bc80869a8f0c943304d4596ea13126a1c5bd0cc135062db86609a7f2df426e4d3d8b6a198269dc5bb0cc12e1e5c383ae9a7302bc32e4d378816197269ac40d0cb934ce250865e9a63127432f4d2f96ea07925c0cb810b2934b65c083089a5702ac32e4d29815a1972693cb6f004d34965be82109a470c9c3304d21865e198268fc32d0cc1347619586609a372dec0794d1996ee015a68bcb73088d2dfe5bf81dc9a2b2e1c3234d138c1e198a688cb890c91343e30586629a1b18443314d0b8c1a198a684cb7107c5341e24f865e9a0b126c32f4ccf97120eca5cfc333066e19b25e4cbc9173e1f9c3f487df0fba2eac6678b9f0fce1f7421987de999f197405d87cb0f9e1eec3d18cce973f2e7c6828d07173e1e8c66787bd0f4a2ef465b8b9717762e546658bb90e761a1439e4d07973e1edc3dd87a3199d34163da87bb0f46333a634c9bf18d22702681c65f096231da680c227045a2d9a67fc6630c76121c6544cfd8cc20e4c33080dd178133ee04f809b16cd30ee32e83db187533e62ac86eb0abd33de069812f025533d62f186ed0bbd332e665874e974b2e9453d4cf3974a29e25cfcb9f0fa92e5e5cb877a996f32dc3c44cf18bf6178a677c03515ba0912676c5e90bda308a675ca550c06295a674c97304fe25d2673c8ab092622b258cc24316320912672c8e919a6239a671c8b9117622ac456889f0d62225a670c9730a2e25d266fc24b0d06091a66ec5f11961336e603828305ba0ab266cc61b0c2e19ba66bc35f01f60d1266ac46308d22da2669c4c1039a197a668c16902ce2d9a5c8c3fd083d2ea6235846d16d12f0e194866097830d846524b9996de0f425c9caf516222d9a5c7c5290a4a2da25a4c2c3057e19b25cec55d0de61562666cccd173a2d245c78bcb101e2e4c5cc87a317821eac5e18bab0f7d2e665e18bab17321f0c3eb8ba90fe12e765d18838999b212c4248ccd173a20ea666cbcb10162f4c5ed8ba1974620da5e5cbcb17422e7c3eb8ccd17321f125d0c7ed173e1f4c3e587eb0fbe1a6c3ee4b9f999a1f043d18ccf977e1e9a666cbbf17821eb25dfcbbf199a333c5cf8ba119962e42667cb970ef9333665b878a99971d34024874a999323d45bf88f6998f24bc5be8930998b24f427e893e998727ac18189ec9983292c1a98a4c974b29dc6518a74997f2a5c5c38a98974f2a7c5c48aa097332f043d88b99196e2e9c3c74bc1978232fc5cb8ba4997f32dc3c64ba3905a2e8c32f846f105d32f66098b6909de156265dc0d5025e04a265cc133007a049265bc78500ea1e1a65ac28503ce0ab2659c12115f20492658c5e30de21782657c3d307a132b60a3866c995701bc5b54ca98cc6182c37a860e97670a5c5d94ca78cc618e43054ca583f60c92651c6210702198a650c421169e327e2168b6c993b052c0a68b66993718743084c998822197264bc0fb192b033c097811a992700dc0584c9189e213dc5b44c8f811e024c5b34c8d862e0c545b34c8b868e0d243364c89860609d25a7c421169e107a643cbe7048932160cb8b6a9907019c0564c81945e17245184c7f97ce09ca63ec57b0b0e19ba63dc53b0ab131e622084430cdd304e29d8c1298ef197c230848d093931d62738b6898e314e46384c7394fa0e5c53f4c7189ce156a637c53b0ab531b632f84bd090e1282635c4b1093931a62a8854f16d9319e3508126986f19842688c370b9617343374c6590ca)) (q (ReplayFast.packedGroup 6 0x2e9c5c64da7974e2f2471c8da69abf2f245d38d5e9ac32f245d38d609adb2e9c71c8bc91ad933965d38bc91c7233944c74bdf974e2f245ef4d6597922e9c6b24d63974e2f246b188c6978b2f245d38bc4979b2f245d38bcc97ab2f245d38bd497972f245d38bca9abb2f245d38d5d114135ee6668d7a9af333346bc4daf979238e45d38dae9b4b33ac6d24b8399d62e0a6b9cceb1ae5332e6758cca998733ac6614d9b9406366a6ccca031b312eee7438bba972b3a1c4ee8b949d93280c5034ec794062822762c5771a293b0e29d85589d832d9c5d981f905612b6e08a8adb02353afe081810716cd3af663188b89d7717a42f6866e9d7314ac2968b689d6f1974171802d1a513ad645581a111593ace13e803304913ac633184870c7a343a757c7df08661f7265bc99918a232da756c39301ba0642755c65f090e197c63684bd0db6126a754ca371472320450f8a229cfb28bc73e8a309d4f2e9c5e4884d17893a962c085609d472f9c0f882749d4315a42ad4e9f8cba00dc1758c829d3b072c74dc0dd02513a6667489809d2b2e146b88c451d0934f633086011a7a135c74a8e979752177a74ac4df09ca2da2749c5f51c653a462e4833d0cc13a3e17a828305613a36181858904d53a2e1af836909d23a262f785e4977b12c4033865c999b2f247298ccc97932004068880299d733ac5e48660974f2e9c01c8bbc9d0f278417689de9d0b2a545f24e8387ee3422740c66103f639fe1ac8d4697832f043304e7d8bae17545b64e7b8212042c2f04e7985da0b842ad4c5583f6315273bc3030b0a0aea73ac36506b617926a7c1f30582353a739c7df01761f72738c2e105b12d362118b4d083d39be31e8395057539b621784310cdd39ae5b683dd194139a621583f30845399e014803b1a4d30e61fb8c389ccb136c2df4c3d839e30f2731c1f71a5d398621b84350cdd397e42f814310c132de4d08bab936627125e5cbcb175632da72ec0631b8d396e05f8b7e9cb308e411d81149caf25f472ac95312cd2b6651785d7146134e669c8ad91a51394e42f813710c139464df82cd1381393e5088a229c9b220c4454e4b8bea1782724c02b1c85391e0fc8d469c8b08ac1128b669c87054c0aa8b669c8300c45b54e3f8fbe1f7471ec0bd01862daa71dc9b7138d38e648881eb122538de5b88b669c6b01146ee4e3399aa1782718ca151c5f289c51b4e2d859e2daa5e4ca5506ca295a5edcda519862e146b88bdb188a2f22715c88b113d38a61f48d0896a7167c5a985a69c4f10ac1fa84229c4b0fe46844e238a3614643374e2182fe06140904e1f812202545b34e1d8bfa17a42f24d5b8996356a70dc34b006e090a70ccde10251385e2fe85eb0bc9385658c8dc7022d38162478e071c0a30a2709cd050db634ca708c3f3085610a2707c3d5173138360df81b11a65382e03a8073083d382617c808d05b1315e62b86609c0f11942308b689c0b0f5c5cc4e038056320a6ebc65d0122375a700cb7b180d37fe2308c529bfb19741f7842b17fd37ee2b2856f188537e62638d449bef119c2514df5871e0e5c6874df3827204fc6034df18b8a171c5b64def8c3e342a6f6ccd3039634ca6f5c133006a35326f4c6910555319e63381249bcf0dfc6518d0a9bcb119c2f885e69bc713246ad4c838cba06ec6414de1838e07543364ddf83ce34ba6eec02b012a03e46934ddb86fe017c1524dd982ca058c5b34dd78cba06ec02d8d289bab334c0e58d049ba712e42528d329ba304bc0998c069b9f03dc07e8d049b9b06d40e18d329b970c4c1888b669b93044c35281149b8f04bc0998b6a9b8b028417c82d89b8706fc0d88c6c99bb119c66e4dc18376033408a4dbf8cc618746854dbd805a04346934dbb89aa35126dcc4fb0ab136de62889c69b6b283c5124db3941e28825cbca0513c62e5a6d8c9c313a136be6b489b49b5b26744da4dab933a26ba6d4c979131d369e6628962974b253c4b14cc7929e25a2664ccc9198d32fe45888c6998322c44664d5f9aba226a6b3c88711352f7644388a0978b2f1443b4ba39746215a5ecc83f10ad2f7e5d188509ad720fc4284d6d9ad235b44d84d699ad235ac4cf4d6999ca35a44c84ce5971a33944bd4b8d998a2e344b24cc5998a2f7c5ec8bdd12313316662895097bf35945ef8d6711bd35966b18d651191358e6b08d63116535866ae8d61113935766ae8d5f111135765e28d5d10f12f165e68bc510cd2f365d18bcd10a52e8e5ea8ba310812efe55d8ab916de010c607802698b72dc41f88c5a97972f2c5df4cb797961f3c65b8cc10fc92f565e58bd5197e1f425c1cb83174935be6b78ba49ae72e0c6b94da59ade35ca6d1ca2d147936865158a3c9b3f28b451d4d9d945628ea6cdca0b143536665058a189b2f276c5ca4d95937a27326c9c9bb139936464de89ca9b1f26ec4e54d8d932e26aa6c5c96f130936264b889849b0f25c44c34d85978e256a5cdc8d31735360e46a8b9a9b0322a445e4d7f914e22f26bec8a9117d35ee43f88929af3220444a4ccd999a21c25dfc7cf17a92f2e5e58bbf0f512f2e3d287bc97cb2a3c5f24bc9951a2f925e9ca8f15252f6e5468a929aef35dc42d4ba19aee2162666cd77199a21725ebcbd7108535de6bb8ba117b62f4c5e48bcb101935de5eb88469aeb2f5c4224be595222f925c2ca831709) (q (ReplayFast.packedGroup 6 0x1e8c3e58eaf17992f563d18bd51ce53f0e446889f1f85400e5c7855aa0033b244b54fff80e20ac27fec5ef0b4d3fee23c847b16d12f567578bd49ff319846e581fb1de5345e2358d169fef30fc3748d3a998b00ac6624ff5858a01b46a84ff380e63faa7f8cbe1116a232a7f7c28516cd3fb61438fe69fd70ac436082b29fd332dc7a84fe7980e353c15b806d16d52ba61528ae905592f867d98be099933ecc6644be39f662f8a6c1cfb31b052e6e7d98b9a971b3ecc5c64da79f66369a672cfb319c93f9630a8e6c9fc72dac60381e905553f862b88560983b0bb42798c1c9fbf18042f24fdd95f22bdc08d4fdb813e01046934e5d855a0aa40f48e5c9fb30dec1be8f9e9faf0df45c34fd5860639dc7e68f389fa7063c0c581209fa303741984fcf809204827e6c2bb15ca0ac27e5c38d072a344a7e4c2dd05060b6274cc96d1d312ede141828b176d3026331852718113f1e33185311a1d3f1625584a29c9b22e46718ce71c993c167828e9116d53f0e63188b49a432bf46904e7f9cfe1982618cbe718613c2633080dd1e113f060cc81930cd93efe23f848116d13ef61b0804704d53eee22d8d169f730da419f85e29f6f0a2c6874fb59efe198a7d9c8d9037e235a6bbcd77109a21527d8c98b051626227d7cca30c3a0aa27d6c1ef05762c7c1394fab887210fc5b64fa999460db46894fa780ce06ec354817a95a72b4c08e4fa585b20b9416d866c962f2c4c58b82aa9f472c8c58e82aa97db19745b38e1f17d93e862d086e50b493e7e09a81310cd93e761f58d089f37179436e85de9f3320ec5ec8e5310d1306632f8097036a197c3568c189a2318fc6884f97982615627cac4bd084537de25e8df69f272ea425e84a29f23011c0904caf966e32ba7c7ceb91e853e365198cca9f17301c7c14f7f8a4e3dfa7c4c06516d53e1e09d8141180d3e1629885850ab132be66a8cae9f070aac34882ac97630c0c5d84f8189f213ec6104f7f8c3a2f426bec4bd1a0938ce2f88e329b0336046be88ab115a228c358889699f30a2c1418cf89efb15a42938560978f13ec2f04d9b957a2b0c5d981f505ea0ac25e8c6631a161b8c6864ec7812e34c270cc2c3057e374470c4e879d0e3b1a5cacb951d8d36665ca8d9897c32f845e84ba1974221b26bbcd7710dd3b1e7638d9a9c733b1c50b4c4d989a270c4ea4bcf979e38e45e3895c9ef72f3c4ac4ec9979e255a626cc4d1d912eee4ec8bba9cc72b047314eff99463bfa786cca31e193de625c842f0841374e6e9865e9eef14d46dd4f7588f60fb46844f738cc618743064dbd844636f2795c3111e553b3e10e830d1d9d38962998e249c27384c32f4b158cc22c5459083269bc714946f14bd99aea2f6260bc3fb182d3dc62b6855e9edf13ec27c8b689edb18e46864f6b861a0c3c5b34f6988fa342a7b3c61d0cc53d964eb8bba9ec701146934e639b96398a7b0c09701613d7e2278d169ebb147c26c8f429eb70bf416c4be98ada2fa27acc099013a2d9a7abce871b313d5627d84f91d0937963008de49ea727147a8cec913a631327a7c4b11e8d3d362e88a309d5312f42514e85890a120c5b44da3941a28445148da31b4a2e147428c451ae23aa46614f4b89e616242ac4f498c4a34527a3cd070dc234c27a2c4f30ab13d0e2648d44972f25cc35f89749b6336c45cb4f4189f22ea263ac4eb18e93cfe23585de9e7b16242b685609e770474343811a9e732c7c5b54f37913e22d2783c66106b6347435d8f069ce719743db8e729c63330c7638e309e6b13e46a24c85832a3212799c65d006e06ec6954e038cba0b8432e80951c053cc60a786629e5f14bc2998b689e5b14cc1fd8d089e570a4c0f382131cc52ec610b8bb09e5319846f88d3a9e4f14c42c28cf89e4b09c435b826e993718e464d4ea18a4e3a82791cb67191e349a790c5270ada156a78fc1b5022d3c7612386b504893c6e044808b16cd33be58c8cef16d53c66176855e9e2f3b1c50a4f1580e63c0a789c4ad0bf23452788cc710ab613ac6144f0183d63c02787c1e916d53c3630e8efe9e171ad41544f098cc20d6c6a34f078cc20d6c68f4f05867617243304f03856e1adc15a4bdb89de2f6a780c2ad0d1a0a9a77fc2eb00ce0aa277ec65f1c0e31aa623c047188d3bee03982b69df3168436a85a69def121c31d86129deb00dc08a4c87842e321a779c0db1a8d3bc626c8d449ddf187c3094eed976a160427a8cbc9dd7049c34481289dd315c42ad4ee785d6386a772c4e71bf136e62ac8db909f230a2771c1d302413b8631c86129dbf034408c4edd895212bc08b4c499892334c0924edb85520ab402f81e716cd3b6631d8d0e996b0c0403982b09bd30a140f38de91969327e2158c9e9daf045457f81169dab108436984249da715c42ae4ed183d2092a767c28503f2377a766cb2316d52b9e2798bda95d72bac573817a998b03fc08a4e7397962f5473987ca9b2f0a8c36082a497b716242ac4bd781aa04bc0934bc99792213441d8e5317ae21544344ceb99d62f6a6b7cceb1add3a1e7438d96972f280c7438b96977333ac5dc4c4d9d0e31326bacbc91ae9332671c8cc8974f2f2471c8ba7198a25a25e8ce3917a12f3e71c8bce9b0b38e46c24ba197922e82765cbc917ad2e8e5d38bc9174535de5e48d769ad32e9c71c8bc91ad226ba5c6cbc91c72) (ReplayFast.packedGroup 6 0x43060328b78a17f12cc2538c429a4f3d5c4e38d26a17b13cc2ef50bb891e3dba7e1c8b5198142ae8558fc29a7f2fec6f88d3f16d93fde2c2855e969b052432f4e6987fa19843208e6908462d346f88ff71a8611642698c9e9e8b16047a250b982ae197a717cd8f136e3d5c4e38f65143a19845068c811c5d32fe6328bdc9abf357c6318cbea16f13a42c28560974f15b45d34b839e2e28445138a23146e28cc6618b82a16b0d4c7dc4d3f89a6133469f4bab97562eea859c11b0d0204625e4cbc920793e667cc903ca08325fc8204c45897a421281bd037175142ae85588b499e721347298b8ca103420415d4ec58be612d4762506583f641925dcc4e91d112e0e5c18bb9170a33cc5e98c4517c92efe04e8bbea16312e469950af834e3412856c1331a3142ae6738896a133426466450a98c52429a7d5cb7d1f55429e08e80d10b3d3bee17c8efaa14b00bc12350a3915622b40cf819d17cd428627985dea13f135c5d4509d897a126a84dce39144d34de01c8d36a13341ac65f505b88ee416a82bc94b12be33a482b509787ba3b5284ac84d1ca6358283ac83b109a394c83a509392ce4142848cc631169423e2b484e90ab535461418b491aa142361418b490575422e018811ca113233c5f15087945e3c14518508588ea12ac699507b86c241ea829c03720a5420e5d485e2a1033f3456ecadd1e7141fe434903ca0f341e4121507d86a6178a7ffc2a11ffd398e5f88e6316cd41464be9040a0d300dc78f507b829e41ec330906906d2198c82880fd0bbe13e427d8c29204941463318f73091e12347b785e50bbe41445d4507b8292197a83cc251048135661f88d58a0ef2eb46f850759ad63192839c15b02ba2d9a692c2791a49417e271905ea0e31aa40c8506f890e3412836cc65111941ae6328d6698ff0a0c7cecc0719552d161f98b4497672ee46798c449b2b25544b34e5792fa41044d04ffd899e3ff27dfc1b101ee3cea833c1ef04f209ca71bce371e8141a60a79068a06326cc7a94cab85760adc0f78caa97c3232c5f04ecd85763f347664d7983ea0ac2834d0690cba15b46bc84e90ab535e633190690cba35e481884fb09f230a47b94d799296198453489cf0cba15b441d8ecb1aee35e481f87b517aa3e6481e88911b0228744d68a3f11862e6c6c2855b09e613ec27c906712be3efc44b8ebd19d23cdc4678a0d1b16232c5f18c8117c23b244a98e571d32410481d89a71b1a26dc6ca8db71eae349e7b28d9d1e2e289c51b8cc31d29419e331863b1f0232a27dfc6631f7e3022834c369029e41a483384e91d11419e32e868b05ea0da410a90670cc60da407e85df09f613e46148f72a0cf419c6938151029632746fa8bb316ea07d46cd8fcd00ea05f47ce8cf7175231fa834c1490cbd419e33183530bca13ec27c8c29204934be0fa8d2ea0cb3f345f34d27842a349c01782d10485418e72b9040a0c3092c343824899d717b43308ebb188618c469d4d659aca3322717cd9d1e2e38bc6754f8f8cc63e3c8124c3d8cbe028461e505f8c023a2282ec9a3136631444e2505b88b63d7a82cc041011636f27d8c44908ae345a6d3cda719d23ec282bcba51f61415604b8f4aa0a70b8c12150518376198c77a861d1a1a3d0c26485ad20593c867b78f20a09f0a641718e089bef121c6fb504d890a413272bc95f129633a472b4dbb992236ea826c3fb1f3936ee2648dbaa09713246dd504999963a52823c1490cbd41162f784e30bcd410e024812a9d4b14747524e6b968239aa63ecc7d0ac13e3651b8a231f1a3a5261cc3eb1871402e266900a9687132426b8d449f1f12342478c911852135c7c74b45968a2d0c64f84270da239a25d3cf6f0b0a15826d4c4f31e793a9e6d38fb09c1f0f7c7074d27805e349c12b82469ae335c46224f718a3a16147b84da3837e06c46984c7398e6368a809d0130f463a9a675cc7319d53ec67d88da89f67404c3d18fb3174d36367d88d8c989f3ec46274ba38f462e8a6b4cfb10f46404c7d98d689b4f1e8c8098da69abf1e8c8098d5e9ac31e8c8098d609adb3ec480987a31f6635b25efc7a317bd35963d190131ac9358e3d190131ac52f163d1901317892f2e3d18bca98cb404c6324d5da0261e8c6ae4d7ba02635ea666d013199a21fc44a4daf9f62404c3d18fb31b5d2e166398b84988b31cc62250419f62264a81fd01310f940f6809887aa0773ec44ca50399752179a81bcc911e853a962798ea4a06b12f464f8c5d98ba108a819c12f023d40c62b6855a99f72d9c67d8bbf805e2efa7edc02f1fb53a962b68ea499cb0b8c70d4b8da0263ec43d18b8d1b523e1c6724e9598e635cc74a502f9946019c6cb502d81a21682815c5f108ce1782814c353022d3bd61a985f11de9409e7828d22a04b198c2938dbea0470e4c78450218b1213cc2ae4cc199822f827b4c6630c3e3da280fc6bd0481407614585270555406e2f785e0a03307e415a501785fe333a80acb051602047263fc5df09e631fa7c3cb9712bd35e6809887d1af1338e4528ce29be737cc7c38b4897f32ffc3678bf8a02705444394ebd912e228c75e5011806a09f478e500f9e2e289a806c4ef09ea2da2805c5c50b4d402665f8cc89b6336ac6d8500785721a5c15d4f379106318c4458f369ce70c040238e72a00b2da47978d449ce70d7c10b826a979b)))) (q (q (ReplayFast.packedGroup 6 0x12f4868507d869641f28cdc6631a261be46855179a2f2197a7a3cf470cbd38d61158e349d8b186c762504d8a46413279ac5391e6938b671689bea33301947854f6d9eda198a8cbc3930565465632f847d095634c274ec0f71d393d0e2368ba908d62e3c7a1519383d20b047c14e298a7638a28c8c58b0bfe2e225ffc42f17fd3b0603a8ec098170da430086610726302a634c601208943de30090f695e70e441c48f9e95a3301c8034b1196222b445794ad784ea2b5c135513da27a198a880c65f08ce44025bdcb7b18d13f9630c8fe4a0cb41940fd8274a31f0da42f1518d97ce462a896d12d0cc5462e139868b04e9462627e8b8295cb28cc53490489833197c1d58c189f1b28347c64aef95de2b940c8518783d60a9268dc195025e346a716c9c11ca238b27c6ca111f19461623e861f1a25460e01c82449da307a47688b1f1f053e363308a1d19023e328c0c1e7054935f632f8ba9090e35f28bfc03f024932e60e78cb8a0df41bc32f4b87873a2e1a569cdc716d62b4c0924d27964628344df8d26a2fb09e4124824109fa0d4c2f0517b8b122e728bccd070dbe34128bbc6a5024545d60329173858a0aa28a7c361008e453c7de4eb79c3e3adc5b351718cc614c4758516f8c3a45128b6c4530c3e1692725c4671c9545ae2998f44a2d331444e351678c0213cc7cd516599460dfc6894c898606322434582729a8f0c0c17c855c9a4334846a34d5d9aba2f82777c47d1ddd34e669c8c069e1f0bb46038f0b055a01947875163808a319a870d0e116d53bae6e38b6b01aa3baa8b0cad716d5457e573915d88d611b4609515b9ba239728acc12f01a604a269bc2a5048601a469b515781a2114c08d515599a63732770c61f0a623b828a9c0fb06be330285fd0bf1a813df62708f7ca2a30da4023826b229f1af41364db79b6e3dba801cf6f200545365b38c0f1d7f3afc7b14f0b9e160a9a8a5cd75109a21548864e4d91163af44528e4c9da713a47695149837e05440d18d30a1570bd40fd8fcc9abb2f546ba885520fe22346ae90ab18c9408e33081f9061a408a8a3ca371d2b330c74a51458cc6149c68551438be217828a0c1330062429a6b1c8971ac537e626b8df8a27f198c6098d0aa22f11d46e74e5f90be218472f91169db3198c2438ed8a27b121c687513b8cc614c465350b78ae214c485b51398cc618e47e34cc1826600fc6335091873e0e943364f498ad63d22632cbd51aea215483f8d6b18ca42444418d6118c6330289bc15102ae384a6d9cccb1b6628d289ac6630c3a342a7f0cc751fc1443e669910ea26701145b35131897a121c88f512f82a2052477e512d9852342a895c14f225534be14b8d2ea257054481251298cba06ec86a512780ea1092890c2792241437629390dca24b313c6c7512383aa405a890c1ef04e93026331847d181141de331847d0c46342a5a7c421169e41da7e8c39303f63f4288fc4b1094544768068f3ca23732140608fc0a23343f45b380451819445e09e8b6a96272c745894d4999a6072c6a45115807e09ba589cb131a45326e33185211935444e580817a9a9312c46a4511196d62f9c01f8276a1fb043487e4afd95fa2c14775510f81be0482886ce5320fd442e1c380d506720cc2884c6610a16141c6a14f4d9e9a28ba5fdc3fd17f6134c3208548a20f012476a51059ede15826f2c4f31bc9436684490d8a0ef17042e19076a02f0e2c80b51038092011c20f510189523fec6984b838696335a6dbc44d0b3d2e4625e8b90957f19841c68abea0bb26b482e8db71ea22eec5c150ff807e09f479250fd820a2d9a87dc2f505b143e623e84a91a6143de27190398bde40e287ac4ab1a6143ce45a8be2a1e30d4c2f25081825e420261fcbd5188a1eda6a1cd430db230fa86ccec921b134d632e83d9085a34d2850cba9214143be33184870c76344a82dd05b1ede177a876c981207543ae2718e8899cf40246738ff899c333844a54be5825e3cea697c2251a5d413e10f904ea14b0864852509392be33a48494b85970a2f92874c4ab0945439e4e28bbaa1cb17dc2e085a697ff129c5ff4c198cbe040460c50e39ef625aa870c0311a993f5e0e08fd6a1bf01d47f54ee59dca2da286ec61d1ded31e63ef8c790fb9339610f8ce4991b00bc6464fff871e3ffa734c5851cd13d6e10a8f5aa1b72f2c6b550d992d6435e4c0903ea1ab00dc1718d28a1a7120c22584551a2d434623a8fc49b6728346d950cf850e2d2415b50919106222c5ee9090a19b26e44e34d8d90be05144304ff99106358463190089b7711ac6dd8ba8957738e46394e5d85d6397255fcabf15763fe26fbc4b11bed3ec623c8fb09c1f13947074bcf82ae197a6c1cd83179d2e6e5cd8bce9b0b360c6c24bd3973636125c2cb8517a540ee81d8d8ca19740ec4d3503fa07626925d0cba1207d35de6bb903e97c723445f1503d90d640f27eac5851fa9324e0df8c92a13b427432f5085a10a197a864c5271b51412e28f904aa047408c3304caf966632ba5d8c58917613326162839305060bd403781fb05793dfe7bf8662988b311432f4bf997f219727dcc3531f71305660a8660977f03fc5df4d5f9abe33227d5c7df0fba3eac71f50c7837e06d46984fdb84423f6a6e0c0f51b81431607c80f516cd358e6b18cc8a187033c0894f5d9eba2ea27edc0f91fb5) (ReplayFast.packedGroup 6 0x400e23590029b3712e4251517b89e645ea897ccd30396355255dc1eb0b4d3d467b28f51172a2aea720c3690c023c92635c65f08ce31aa8b9c06322e53c7e5b58dc700623c7a64ac1bb192a390478f4efd89d2406a773c123021e0482723ce470cc145be0f58df10b412af632f846721f130fe61f90749f8f052c0a68bf7029e05447e38abd16ce45bc16e81e717de3b9c7e38abd02962fbc0a68b6705ba05445ba814f204644e48e88efd029a052c55e8b6703ce3f1c5ba853b225e339432e4efd9bce37d48c0806900ce197477e8d0900ea366a773c34b01f63b9c6f58ed1239e328c8c08ae902d632545b551cf85ba3e0c0a88d0b0aa6473c6e8811b037e05b469b4abd9f8e05340a5865f16de2af482c828b0a4e14ec29c8c13183a381c8978c7722922ef475b50599f8e053c0a88d0b0c3a328c02282dd23060a0c8c9810d06be371c6334c1d821a0d2c0178deb183a301c739c34b025e35328a3ca271b3e451a65ac1e904913f1e0a5814d17ee3f1c65a8c9d1ce63f1c0a8814f23a231444cc8c81109a2e8465a8c9d20b2452c4488b6f029a43f44d689cf199a318c460894b19d20d7c0228e21112e35fc5e98ebd21123b246c48c4f1b1e474c0f48a0d1eae3e2450e8d9d1e6e304c29c853b0cbe05445d48d552292375488781211966345c6ff8183030203448cf8ad29e6f28745068c511332273c53488c10cbe252c7b48f371e11474e65a8c9d008a0d7c0a7814d21fa3f1c0a58bf723a62f8450e839322322ec40be834b005e2f5c852824317ce467c78c4be192962304631884d174233340a68cb521fa0d7c64e80451c42225c6bf8bd319d23f1c0a8814f23a231444cc8c8120b2452c4d689cf14d2220c44788a3117242247648d89189e363c79b8be112a63a6481f89b7138e3d947438d9d237214e45ed9093196e3d4427c8e390ab2289c5d88f8ca37332044e7815123a231444cc8ce91b12313c6c7894b12a63a6481f89b7138e3d947438d9d008a0d7c53491b90a76273c7a59093196e3d4471c8a27146e41245198a23141a28428dccb6f0cbe05445b48ba91aaa45248878d171bfe03441a5802f1b9139ce330839306b60374739828b0cc20e4c0a6814b22323e240be91b89ce701147c48bb103d22c5478c9060983b30746e4816d02d63c2a60ec17102e63c2a7c4c14d21fa0d7c64e804518ce052c0a8839322322ec46ea817d1b8e467c2ee8558a3a7054432f91d11ed20a2c29d853923a541665e58bd50f9641643da4cb59f8e26b44e7884d174233340a78a6918c6197c460815112962dd48118c8123a226646288ecf050a079c50e8cb50a76474c441888f1b022f4c7c48897114622e48448ec919d207d46c48a0d189e363c7ab8d9d183a283450e8c511332252c4af8e7312d61f2c4c08bcb207e452c4db8f37138e2f847b289531e2e424c5138cb71ea23e327c4c285204605440c4818718da3aac31d81bf22ca0d2c07d8deb192a301c15a8f0b03da3e228e9c15102de05e40ba817701f63c2c15282eb0cba3bf48e94c1d83ce05446f2915f183a368c6f491cf01f6474e6e88f3a996b3f1c0a8865f029e408c8e88c81109a2e846668a6918c623044a58f691bea3b644418897111e35fc4518bd3117242247648ecf143a0a146288999135a273c4a58ce903ea32d46c487cb141a313c5e58d8f22963d5c79b8d9d1e132f844a98e99207e3d2c4db9093138e32dc7b28f511e2e289c7c651d18a4e3dca7e3c14f02a23f1c89c8f85072e19848e881f7061a3c228e8c14d0296054488c85dd1ba9473e0b881731b2d31d663a855ca39b37448e351cb8b1e2e42605c6010cc207e4605504383623722585c0b9018a2c2c8218424a393029405182a49d7f024c0168ebea38f04a4345812aa37b197c23a91bca38b119c2f051c1a382470e27c85e4a38333542f151bf87fa161425e8422a37b197c233909c9d53121c75451bb8a7214ec6098cd5178d350e6a18660a00b2da426a9004a0d303dc83451b983e60b0415a51b781aa2daa8dac38d050e353a8d9c2871a1544d63318521226946c630f919aa35f0d541ae866c9a7334e41544b19869600dc58c51ab99460dbc6894b99860207ec7de4eed81fa0da46604ea39d462daa78cc2dd1e3146a6298858109ea15848d484f51dda334410b82ed09b6160430085e7069a0f7c5cc4cd18c02177a776cb3516663bb417691a909ea136c2c0853116de2d2c236865f042a334459a8b331dda11b432f86390a620eac8d58b8299a33f7c30083530a2209fc12581e702a233446535183850645d25ccc511173209fc8c151ad966e2ccc74bc6011d2d46ae0a891aa979f3d4462889c49ce30a0c73851a9a35218e42988151179e343a8d5c3771a1d46a659b8b3321ed430603790c0a09713c482551a788fa12ac6f64b898c0e2e227bec5891ef9333e1d18cce97f30fa45fc4b898b222e2274dc35b1d3546961c78df52347304c3314ccf85ee333a733ce6716cd46860fd9196a33f2b2c562828b180e3c0a5d0cba110be35dc765883b0d4e21827a1cf411e8535765608c9ca22f12f488b4ba78a3a2e9a7c9c4871f253ade75b865c9d7f2af475f4bc5978a35725ffcbff0cb9454630091509fa30d847e850f9a1f2197a87ad0f50cbd2e0e10b8b82a1e30d2c8784fd785de3f5a86ad0d50cb946760ab8662a1a3)) (q (ReplayFast.packedGroup 6 0x355e6ab92349e3f03dc78f4b0996122c2a806d00d20092c4e1c78b12994b3294330512386ce448a79bc5ef1e6d467e298919ea30b461433151ed8c3a47b2789c6271e253afe10c8ebea3a34744331524989123eea8bbd1770cbd30e62968c38a203334c03a80b3084d34960f78d24a297452c0d691011d3d452e88087b717aa452c46091010f6e2f546ba8d77249211d461f84a908ce34c2880d24f220205843315101a49e198c5e9894b220223046229249109a2e82924d24924a544065e484ab22962f2c3e59101166631ac6838479083a31d42ab904f1c95341e2338d06a203452c5e587cb18d611ec255910108f210747f0510188ce341a827c3a7209d2cce5998b392201493e92781490cbd493e927814922ed309e2b28c26a49f052461f51bd979221345d091bd249e35fc83a4c7b89d231ea61fc84d17422f2492488c1173642248de8c3f249d3ba62748ee8a4af13a42b88c130ab5495610a8baea437360490d5253973646f48445251a1122e6a90dd21b17353e662fa84e90bc146f64488ebc995f13dc6575085979635d26bfcbd521a21eda927c891111a338a657c3df195d2f4e0a488c117a6493c66692491afe360444788830cbe12f484287b717aa46f47cc524f909a2e82901c89718c6480a926c0b500c602c26bfc897199a318c6bf524b9aee492666688911b01377e1428ddea48f2fd40585245891a3c82921cba1110633344478d8096270e5c6894b15962a2c4c1205241837e06d4698523f844248fa673c6011d1143560da90d49ac33584673523f85c2086c01b8bec9d6f15c475b523d808e0da409186a51f21358e2cc8e6499cf339c6b1523b808204827afcf5f089e16bc2d24ba599a6072c70952058506464a8bbc46721f13b8e1b080dd1dc6074c0239176996f26b465b4ca5871a32925cbd093172e4142860c197058a43026fcc4e10a7237e2811d0232409410682890411f0e2e9291cc1d5202d48de17591809dc7011c1b08ee2a46b32c42f084fd175d48ce33185371d6145365b3802f22993d3e32f84671e9d30e62458c38a3b715e48ed4d5183ae35425c3c385037a0b7c5c350e58c3a439260dc65f1d0a427287dc1ad21f5388e7118c1b1e3930d61b4835f186930be0238c2ea46303ec5678acb158e0d6c7754f4f9e9e197a740c6611ed63a02917cc211a1d48b67dc9010a45717ec2f585e69bdf05441bb8deea4530da41ad85dea44f0bb416e9020a44b45dc090522392be33a46c551479e2e451a910c4f31fbd2ebe17a8bae987b197c07b8c3ca43f02dc01880b097b70bf45ed521d83ea089c135521b9c9a422290cc4310afe10928f3d1e70cc12b4e59b8b3315a5485e2c48ec298df15c4637521599460dfc8775199980e46645b54be5a1fe301a57fcaff17c9484e8eb8d89871e362280bc367202d36261438f9c9c5b2ea42ef4b6d842e43fa5a9c4a7096619ba69ac5031fbd37f632e8575099e37f469a8b5316d92dee5bd8e2c9bb70a546ed4d879b0e36247c3896a9fdb0e347f64d79808e0d7c1354bf196ce2fc46bc4d6b97aa35aa908c3fd0b1e10a2907c0dd1e313b8e06e8ee2a41b07f46a1520b90aa41fa904c61f23b141761cb83711f6d47de5668acf23ed34965678ac91a49448e1d0912297770aec15a83031c1545a64d68999134226e48b48d99196e2eec78b8d9f20b9481e175902e98bf138462f4bc383f22f0a902c14b16cd2afe3308361157d2d562288b55092e125475d85a4a407228c45c520195ae3b326a5c663071a0a1c6a551ff89fa404280fc5ef203d308e2fe8c22a05f187481751fd85e60afc8035131850e3eda703ce0722612b461418ad0a3f742842798c7aa3f30bd489051f785ea463260ecba918392cfe4418c631ac92cf659e8b3ea3eb023c6478bf703ce386a8f9c37f1e1237fc7874d279b1e26dc6934e6b89fa13cc5cc4f55a0563d5488f4b3f967e39aa632c84d107631928f8c4f5225947be2438d12a3db328c03382a4a33f01bc8cf51eb860245428f4cdd11e05479e6f88d42a3cb180427985e4a3c713a474451e180de371a8efd0111f3930d62f88c34a07313a481c4d25980e07a46924ffd8c3a3ff2578c3531dea337c5788b0f16cd47760f5902ca3b7159c2af4d9b894a366a6efc1f51bbd47661cb838f1a25475e069812f238d47562948c38a03f00dc1a9901e9b4717bc17582131e6d412601f813302593be601a8133022d3fee5d485f108a640ac2f18bc70b4a3dbc2d58ffb1ebd40b68168ef90b4e0d4c6e44f8d86a60d2c2f14bdb83ee3ef28dcc56d209a3dbc75b4e99808e036c78cc361024142960618d2aa03f407c79b4bd797de4602751d0ff1e1d44565f38361222a3a8a5f0cbe703e209c2784cacf1596033c6e38fbe95a72ea482c4dff86a617c46f54cb584f232d2678cebb19e13cde1a9803704853e26033837f230134562f684b30ae6186468a51d38cc6123489c4e218cc6123c89d50fd8b4e1b5c2d14eb78aba1bdc2ad4c758ae231d28bec1e922f92ef627485ef0bc145265f38c7783d241828d8d1b10cc53e461b48f9098cb394c6324c1d9922334282cc601217931fe17a8c7ea31b08548c64fa9872e3ea269bc4f319a1447e233911e95ef13cc57b51cf980e3c2a57bd15f19a13ba66098ee89c1f11b47074ff78a623fda57fcaff15ee471a768c13322fd) (q (ReplayFast.packedGroup 6 0xb8c0f38beca07b40f491f846d08d6304c23e8f891aa540f6236846b254a3ae481e525586c2495291fc65d247e119c87c81ad05d64a940338037034a34a291fc9cf0f6e012451f89ad1076394c5ea923f215234dc4af8eef0a4e26646288a0d19023bf44a5884d237a493c6748d6b1b16313c6c7920f01ee443488b929311821f7c44b928f19a64a0c5e28d5f200249fc831926d20ae28748b4520f939e2834777852718a226b44cc865d21523bf4927923f1a6e257c6748d8b189e363c7ab87b7107614ec4268d6b237a252c9528c81051611f45ea8e53009228fc907847d248218ec84e905b235606a41b48aff1da23974092520fa51e37549079001143a435c6ce89b7138e3d9478b8a27146e3a541ba8a689b3711f46cd4c278afa309a777d2a506ea3da28bed17d16d542a6235846d18264a941ba8f689cbb301c72e4f4397523d0c26485ad205941ee0998cc11df241ec1a981eb215148fe024847d0cc248fc29c853b1752375493f523fa54a40f667e83731ed1452e2f88d5697fb188c937862b17f94a9695280fb254a19740a7914b01ea03e407e866308fa40f4920865d006e0b8c2ab85e1247e2fb40f38f36a21b1054949514b829e46c4331903d254a11f453487b71aea19744e790250a7214ec5d48efd1296452c88b884d112e21548868eef109a31444cc89ad147e394c07b9293118245dc9418415211220ec3ef8ec9178a357c62789532512331c6c789b72082271c65b8f50a07b053c7b452a580924a940a7903d0cc6187c23e8f6923622c4c7d68505254d3eb614582f5009208542ab919f0a7214ec7d68e2d1b8e0da4633503d86be08a417a86630c3e11f47b491b116260a2c81e919f1b8e319a670d0d719c24a22952c14f254a47ec1af866308fa48240248f6923620a2c29c853b175244bc7e7915319ee301c0c08f02a3f7394c0a78663139e187c23e8a690f6e35d432e8a3f1ed246c481285390a7626648fd8ba912be44bc77e894b229633a46c58c4f241e19847178ffb21ae20ec8008bd51dde4a3c4268d6aa41f012490752a5829e198c23e92090c3e01248b892a50cc20d84685828b1fa54a9e28783df0bbe11ac89f51fb8a1e14348fd51b18cc611f48d852a58cc618ec8c24e2f941a26b46288e2e9b6326646288db0a10305f40c092249e2715bc7894e61945e28c47a68e7d0ba6398258bc287180e3c0a7a4c4ad0bda3d228bcd29322f234cc5d48f43099207f458b908123153d767a08f5ca2530c2c5c14f89851e1974175815b00ce3e2432e8e1f22514a8e14381fb06c249fc8fe8cd303aa4a4c6338fd922b547a6282850f0bc941b6836889e9fa7319c7e991e89bf737ec7898c42a54301241b492249b532e3c6d44d518392354294fcc130ab53a86750837723114a763318431085e336294dc25d04c64a666608ad0a52f41044d04c7590aa31d294ac4990bc14a4e07b80fd22f149ae44b926aa0db394c8365291a10a3bbc729928e9dc311f4770528fa0da2d72946c165181d49de0a8927699af08a466b501b89c6406a850d05121953ade2748eb6a2d73d148b5852f21414a2e871926ca513254c81f5287863e0c84090526ba0da49aa942d06d197d4a0e20d87ca9b7703f407b8d3097e711ac8268bf31b754a0667b8c7f1f52336a93fc0dd06c2489293ec0fd01f6334281fd005207d49ee3318eb920ed371610f82dd1b8949e63008f3e969703f407b90f4a29f07ec180914ea4ef49dc5a5846b029e198c6098f68a4ef052487a527586fe466262fc5711826317a7bbc4df1eed49ce1a08353196149c6842884d10a949be29386129eb70a3c16e8f5aa133225c6319098a4db33a486b526b913e49a66318ff0a28f287c6c389b718a236444e38f571eca451a725c8831c95499e23585e097f312ac5fc526589fa0c0c1698558a4c710cc061865c9a3304cc01f8d189617254c585526185661b0c15c4fbb96d22ea47dd525f92aa331a7f7c2891fdd444e583911299670d846594d118bfe344286ad0d50cb93dde2638f76a4bb03ec1a58deaa4b728bc2e98a30a4b3198c29a8eb0a0eb43b46bf903aa163129c8584ff383f60e4c1808ff2a07f435c81f8d7f9f0e259a7f0cebf16cd2f6e8288fc31ca9391613d82f304e92b0632e82e119052b0e5618ac11c8a2f6a813c5b1204d40f60f78277163e401a756c0730d523ab28b6c5f122d942be0a88cd3215d2f565ea903d109a35aa58bc1bf1dba0d4c8544fa39f462c5c691522f8c7648ba725ccbf18c63fc2659c047039e32ca827c7cb209d3db660f8f6ca09f3abc5ef4c759ca641fa683c2f5159207bc5684d138afa15942b04cd999b231046894b339ca641aa8fcc21523f145261759148a4a704cc0978c7e9cff0c340fb8e7e9def18742938ef6988b371c16482cb1f3d3bbe91a8ebc96c735ac8354b5d912e318c44f90f296bf2d845af8b5d16c631047774bcb979640f442690daa437394c8364d7b9af6486a928cbdd246a360475e9250a3e70a1c8f94af18bde2bc25d1d085174540fe4c1903ea197260c865503b930640ea6c3c98121953dee7bd8d86a00b3dec4b64ec99d92361a585cec912d92f8e45b8be297432e844474ccd974233326bbcd77111d48d66bb889097bb35dc6665013a0262f726b3d0131acd2f66809888c97ab2f545ec4d7597aa35d25e5cbcb17b1) (ReplayFast.packedGroup 6 0x3c749324ffba09211f492b9241226612ac6dd8ded23ae0bac01b861f23b23fec8eb8dcb22fa30d46604ffb9ed2461429c853b233e47747fd84fd1df2448a932c5fb24263362824d13324ae11f42558ded1b76198467e839306ee3bf47b49185233e412292bd13308fa12ac6dd8ded23ae11ac233846d24ae304c17580370c3e47647b49265006e00fc099827d0256346406c80a9251a46f2932d213162e49940379123996a2daa8ded0a703d63aca899d13301ea19748de9123042a11f471a82e1248200dc7c48bed1e6e34bc2f085571bdd46f6768895f226603dc460847d1b7612a489191bd2112445c5e48e530f6e20ec4268d6b24d6438c61f9223139e314451f89ad177a418c6748a0d1b0e43b44db8d8f138e3d5c7b28f17029e29a46048c72a267448c23e912f22661974920861f23b22ef41758037249e197455e8067035a34a2927d24f1ed246148cf853b23ba3dbc27e8f5f06a63852927c65d177a00dc17592411b97475c77c917d962e01bc8be4ef999823ee477c5133a24619743308cfd03f60e4c89982e11c6a3a3c10a80711b963da492790c503ce3cdc2ab85e0a49f33f4330865d226638d41c981fb1d1e01c46e5918508fa448c6ea8cc91dfa4122899c6611fe61f2c5068393224619743db8e531da2257c23e8a3f135a273c899912f1dfa26644a58ce9249e362c627927106ee33f2938ca691ed246148cf9049222e36ec07b84a9118249c441d907f109a49fc8de8d6b007e422493590872002451a824c47d0c3e46cc33080dd06c20e4c0fd8d2324824124813916d006e405401b839301ba0d8493f8ec71982371c7ce825f22913c767458cc0a24711b42358c13029e3da255fc47d157e45cc17a821508fa05846e991230c3e476471a803701fa464478e803701fa119c66981c71bda37342568edd1e760d4c1a7835101a2433c2d2910116ae382a78ed1d72426471c5628cc11dda09f406c918d1d163c740fa8e3721e12d5e5ab8c42957f03f4233847d0cc20d840fd80dd07262afc17a9253199248fc8aa91c6957f187c67e866103f611b4235847d182644fc55f8f2b254641e40228fff1b960c0c5b88f410ab149ee311846d08d611f407e927b24de05848918ed1042a38d4589925305ea00dc6ec847d0c4646cc58980fd08da119c2358cd3038e37b48bc8edd22963dd26ecd1d71bb149be236846b1d7244cc23e862324de18cc93b8f4917fa0c0c1808b9d0abe17642b1854320ed2ff6311846d08d63ae423e80fd226649ec589803708ce2ff4311846d08d63ae423e80fd226646cc937927b162600dc2338cd3038e07546e6907b1e863e747ba914b1dad2ff69098cc120f60d9c1ab81b5038206e46e990cf17fa01d45c58f40a0ef43f45a784b91885452e03a834f06a2433a8eec5df0bc216a48ee901e9bb30bd46ec816303ea452c8c651f783de47da5fec5270c4649bc31586330ab6158c5fe8ebb0bf617928a3d063228d44ce67e837718113ffe0fd836104d63ffc8995079981e49947ff4ed19da241e42799278a0f311f483c861f23b141e683c8ed115ee41dc255847d1b760bd48d391d7253649dc9298c7f238e00fc66080df01ba417c12c807500e648648ef90b51d8a138c70b8b890c0230dc3378c411a7634f42e78c9f17f1477e57b8c7f05060bd48ef803506a6346469a8433084941e666e9077234e12ac23e8dbb1da22bdc83c917324ee498c81e8df4a0ef33747688d3708fa3b4457b865d20ee45cc93b80fd2052074c669865d1da22e2493b847d01fa37b4256847d1b9a187c01b8f3b1dba03441a985a51a6a2d3a814d2630c3e4762931d1d715ee0a0c17a8c7f007e3304018905f06ce0d5c12c826700ea01cc68c900724c602fc5a48425038240a469a517385c20a0c9298133025e3ea48b98ddca0bf3a3c9298267024941e686490779da245ec83b865d08fa188c8ec907920be49cc03a92a508d611b475c8f75213e40da939c03705c60bd41588255048a0d4c8f25079842a45ea768c47d0cc20d840fd80dd0726348c30f91b31da219841c980dd03f60d8467e927708fa41e471a92531d1e01c493982651622319a939d27319a6373466980711c16373c281850b024e179412d8af0a4e719841b08129024603f4862825b24e6406c0f38cdea0f3457c89792732036489401b826520f13b4632e84ab1b76469c78c8ed122b209a4766507984b63c7285ac5891ef141de14c829d20ed2cbe8aa91589d8f045c094836920f948fe3308037231a405406a8d22a3670a2c8d9503d9a6e2b4c2358c12a14f40a4853503788d640da93bd277207943e614182f91fcd40f681e846721f2197491f847d09523b1c32e806721a937766838b6aa29701bc0b28bf0a07b19740dd865d006e48fc171903d0092452c10a8ddd165e03d47c48bed254a0bd40fa826b06d242d467a9078965f48fc8a5865d006e012423e861f23b2494c08b8fb918cd4a962798cd0a29748fc32e803705c6012423e80fd2296187c95291d905ea08549298c671e76045c1b48b2f06ae03441a98b2d21e2167c0f584ff04923acc1299281038e42328a5c46d08d649ec1ba92a498e73fa4639503d809248fc81e8467229619827baceb91ee940f6330923f0cba012423e903d2482355c1a980371b924954773836921793b9e33080dd08fa44bc7734f898cba))))) (q (q (q (ReplayFast.packedGroup 6 0x346613e80351a3135a66b48c51189932fe4418cbea2170a1c8cc4cbf997e48e2653c151029e329a712c151029231aa6edcddb16cd3a4e833919898df15c463884e918de3a4a88ed11d091e38925eecd7717b92c860df84b1023533f65088db51f422b92663c94b198d3d6e0508f5a9faf123c5d3504f8f6a413c32e4e31941a38c291ccc6321e52f6e5ed89a09c4b0fac712511d8a4e4472915cc81146536ce5098db295cb28dc5724dc585060eac6e24db3943e36845118a391ae62e146d98d70a1fb284c7d04dfb9896252a740ce391d01309e78b8da11902287a789c5311e8945ce8b981490cbd32e651b8a1114462b9280ccb671fde40626cfca23170a28e46cf4ae59e2e2b9294cc133253132ee07b81cf197632e294cc1cf2531302603182c505553b0e23191ba9d33073c74c4df98cc2035419e8c149f3b35c45c250a783d6429a5fdc5850a3a2fea688c4c30b1634428bfcdf322fe301a661ca3f198538562798cd0999728dc66552418212042c2f05129941a393a8c2cf6f1c653a066d28e809fd7394c9054c05994a2e12781cf2d1edd2e8e7298ba29e0b28447824e81970a28dc6cfccc31ae131364e28c4c9c7338e46cf4fa19c7228a278bcf171b3d3c1678b8a289b0326e44e44d93936e364a5eecbdd1b0133366668d809b4b29a46d24d7394d235ca6b8ca691ae147f65358da49b7729ac6b94ca594d635c26aec0691a1147ce2f891f2a04f0e5c813522fa45e198a7b6cf6d0cc5333e1c88cce9a0f2b3c6834ab99572357283fc14f0cc539fe73f8660a16342c432f501397b2404a5c3c349170d377e1098dde9d7f2ae475f4bd997aa2f62908c4bd24212e8e5d1907e9ed317a42fd85e4a1eb313c6c84e13897a384a8b9d133029e46c26e9c7b71ac13cbe2c2846b0bba11b47978558a4230f74216921098ef0b7463b4b9f80564052899c149226532e665c90f8a2ef0d545a44f3d8a4e3cf2899d13322ee2e7a667c1d5199d44ce5cf91331f8e2e7c8998dd322e643d47b480dd06b60c2c6524f699ed20a2c30f80fb01ba0e4c1ad81fb198236ec8fe8d231e0a3e84068844f18262dbc74080711e0630147f58dd1180e0bfc8598335069203ec6f08f9f1d35374e5cf91771ba643d45cf913322e60e4c8c28037069603ec23e9129042e3da429d8539233e0bac5d492411c29374e6e98b9f1f3a16246fc84e11d8643da6e9d133173e11f47ce8dd31812187c8d98f13230a46442f78c271bf643f4263922b226645cc1ad80fb198207ec8fe839321ea0c2c91c8fd702c633f459081c72216322c7e8522b9ed214ec9155185973e45cc87a913306ea3da48c285b11c3645cc5cf8375230a16cc7b4853b0a7240e270dc03705d614e429d861f08fa0d0c5d48e1b03d6431c8164f9d850644cc07d8b9f0c3e45cc1c9847d1f3a37546bf8c8788da11ac89f5173973e45dc8b98b9f0c3e11f48d991d921ea0bac01b9133069603ec1af82171b76321c5978e14a2e72e7c23e913321ea374c30f91d90cc246cc6dd821705d600dc1a580fb1e2646442f79173184e310c7d08abb1dbe093413c8dc6a45711f42748ba9184e48ac66c5173a2660d7c5cf861f08fa198487a8dd3181246cc8ec8f1301f645cc6bf8f69230a15543198f9d18ce334c0e981c703aa01246e68e0b169e3c0c7d082bf0586322c8ab4d7fa1ea38d417a8b9f0c3e11f48ec8dbb226603ec1ba8fd71afd3026604852719ae133c1ba837716be0d348c490fd1a2637ea66bcc0906ea0ddc66b8ea09e9b3d3492d8bad1cc1308e61185e6973f053c3314fd181f607ec7e891531b7647f45cf8dc716d62c048594ad9945e28c456c833d1f552c861c682871b760c2c7e88b1716d601c45908b1d1a0231540228e6299fb44cc1858cfd1fa2172414381fb23fa43d406e80fb0bde3a6c8e690fd1fb23c027ebc3491fad35fe0b28163071e35fc5f8901702fa06046224ead83a63ab27cec28305ea454c8eb8f9ca34f45645b550f58cba053c331847d21ea469c236861f227d442688485c91a493f261d48fc89aff0e3c0b2817d17e131168eb91c702663112655c5b3143944ce899814f0cc531166228caa9f930bd410a8fc89b0f361c6bf90caa34f11e423590f4a53300f462c4dbb80de0b14781513388fa44cc2558dbb253244cc8d38b4b05060bd48eb92131f3a0e5c8c25299a5323ee25a5d133095611f46f68b4b2532475c92b8fb921d212fc93b8e2908fa300c60390e9097e366c30f91d91a2a46cc7ce8f151e060c0c03a8425086233c494e4e29895611f46f68b4b23ae301c1c7828724262c5c78a830300ea01bc714842516d610c45be861f193e3ec42288b551ede1244200855c9f7333041b48fb90bbe33d48ff5257a4ae1ed46ba8bdd1ca644cc23e9299109a215483f92351b02434475e84ab1bda2d2c8eb8eaf139e3144768895f147e26b43308a1f19fa0d840fd80dd07263fcc6608d230f960ddc30f8efd17be4a4453491451ed2252c6c19223200226648cf8ce921da435c5b590871a4d4a66235846d1826053c7b45257a26612ac23e8dbb1bda475c92b82e12532198493d91952482058430f91d91ed2461463f85570062477293dc46d08d6495c768927724f62afc6098f68a5330bd41b081fb2531495e23e9133095637b46dd92571f8a366c25f90491ff63b146168cf5184e) (ReplayFast.packedGroup 6 0x35be51f8d6e989f313c6c950eda1da363a81dd03b1b1d364681d8d9097b32f646715051a0a2268a90dd21b1c953eee7428fba98bf317c3314f5b87523d6a709ce130cbd486e5d1921a97e711b45f94d5d88da11ac6ae8b69201a2dd40f58dda9abb2dc41fd8533090a2d9c6ae9180995b198469090649b1b217c4308d8d195937163da8d751b8a220c5ee8d7717762e34331865d1d56273c8b88531112e480c6318cbf0f963abc7938f710b0a2e8c4a589991116361444f8b5d1d92313c8638fc325122aec6dc8f4520c626848668e810cc20e4c06e8f2f01f639fc6ea8c0d008a3272740ca3f1d022f3c82b9009029223026dcc6630a6236e265fcee30cc133b633186150c5a3432755ceab0cc23ab45dd917117193aae32e8eaf109a413c3e58dc511061ed46ba8feb111635dc7268eab147e2f745dd8b8d19d233b441d8c651ca632fc6c18f7b029223049198d61112e2554631900520ea3ecc8288d87157632bc33083611d5603748579225008a085416e825b203619841b0865d1d562e345dd80dd215e489412d8045042a0b74236919b20c2079c64e501ba03641840f38c9c995f257c6d389a3219a32bc729865d1d5e1f2c4268dc511062eec5c686630f6a47a47eb894b091a36bc89a8999250d42be3da8d751b8a220c6bb884d1fd63934445904f19da394c65f865d1d5e1f2c632883b029223046b08955200a2f746c18f7b20ea33a47558b8d177648cc63188971f6641446c38cd3215e2aec6e28c631ca633a432e8eaf0f9621343318a3f11062eec5c687b508d611b460f8fa10cc20d8407e8cc1177611ac55d865d147e2e342c78b3d1c4e2dec73e8dc518c6197475787cb1ca6220c42687b51ac22eec5c68a1f0cc647a4752911d129626648668cf31b5a439c5ca8d9d1b4a2e147188d709f43257c6d389a3219a3f5e729865d1d5e1f2c4268dc511062eec5c686630f6a47a44a58daf250e26647eb8dbea50f4a1c5ca8fa11ada3144626519b8cc6466c7bb8c2899db389432e4caf8a62198a88ec9a11346266488e905699f7053467d4eab8cba05247558b8c9647348c59182a2a53348148cc4eab8cc647a47e34dc5977646c45c64ea78cba3abc3da8ea69847220c3da8d75109a3fac445904f1c952eee0a4865e9f4328347d05245891e4912700cca11c022eea6fdd28b1bf64a225c6cb8d0cc2308c7da8eac971b2e343308c231d5a12f43318487229e371475586630cc22e346118dc51d5a453c94c8663171a308c0aa86611b8a32bc75652999e124a646764eaba2be34126e2cead097a121c17c82dd05063fd49028dc51d56341407e8dc71f32033c5b5803d1bd631641a8834f016635426e2d14f1b8a3374784929916d5308e61181512049308e5068c5113321974757884d209e1f2c3da8d751fd648d45c691331106393444589ad143e19843318149118235ec8448e4b1ef6313c6c78c231076394c7fc8955207e309c6cc909318a226b44cc87b50cba3abc5c691331aea21347f5888311161f2c8278a0d0292230472592351af639348448f7b189e363c6118e5310763fe44aa903f184e36643318b9722a619825cbca3f172e2e3414186610cc6121c25e8dcf05ea382a5cbc89718c63ecc5cb89a113662eac7d08c4d1b5633cc6d3894b1c1e257a849c9cf21263d947f4900f1f4228446d98a3f144636c492e8ae5145e28c4843833d1d6a0b14837889700de33cc8d08c2d129541be32e906f19da11ac2368ee920ad383e2f78e0e984719740a4815118d54a7e77e85ef09d215c476f846b253d33b632e8d15090e3d2c81084f322be0a2c2b38f0f1d5245942538ced18453d6607b8e991eb2453273dc65f1fb60b746f48e42995f19740e7914f0be239ac6578f4b1cf6485c73a8539182633547198c2116e6314c76780df24762d9a5c6c1490cbd3a9e7538b8d1bf737ec4af50938cba424c5cb8c4b198d39b6736857f1701399622c86410b8e18047324b63909a2d8a943cc5121cd367e899865e984f26b46288e3a9acf1ed432e87cb1d5e359a863c84d218d392e7298e4a96c7394c5b14db1935a36c28f4d0b70cc5466e2c786631eee406c2f784e31752466c8f490eb1c3a0fe421286051fc9381662890e69c1707ec7058e049d033d945ca8a0d1f4328447d08e81184e32046d28a1f1b3d346e0698d1aa2a72e1c1ad80fb22a64a1a919c66320de48cc92c8ba8a50f0a0c17a81fb01ba401c5688e19066a346a659c047039e0c0407b8cb325324a1c7f34e0b831606341584dcd8cc207ec1b08d229d9b28bc5188319067a3b32702c0dd0726381294cc0f725312eae4d68c511755339e2718ce699b3138c7ef4edf88da13b42f04bcf9b5a2f3a866cc5121992aee6288d909a37033c68d4b2fa4ce2e3a6bfc149118140b62a385450abd49262269248a18f413c5994ccf86ba333a924c4632491317e24785371a1d40e6441889718c640e2707ce0f09c6499c62f50399666402284bc42d212d386e25e8b44a23f2b1456391149ccf303c733506f897a41ba860c1b101ee04725f0cbe116d530ee32e8c3b086643025d7c361008a08ac5d74f998cbe3aac6e18487097a3cee6e78f3aa2bb197c331863b227a45747694c718ae231c2761c5f51d863e62702d253238d3b4e243909c98e313a432e8c711da630ec20c84171c0a447a7e8c5851da5)) (q (ReplayFast.packedGroup 6 0x3f0c0a78b0b169a2d0c85b84f31b8a2d345699279244249f46ff81d323ae31fc0a891a49687273c9228f65133233846134f6d9eda389432e4f6d9eda053c3314f6d9eda273c3da8d751766220c6bb920317ba318c44b883b17aa38ac8798d83216e3ab450e8c51135a371432e8b4312be488c674814f247a4a7c922894b1332400486b90f51d0e33647a98b6317b548f60a790b716861ed46ba8bb3110635dc9018bdd18c6225c41d8bd51c5643cc6c1922312be3db44e78ead143a37144618ff121c63814743900297b72f6c4d94b439eda273c3da8d751766220c6bb920317ba318c44b883b17aa38ac8798d83216e3ab450e8dc519ce252c5b18ec91f862c2c7028e87029e400a7b6cf6d216e0be40e98dc5168648f44a54b43968633a43da8d751766220c6bb920317ba318c44b883b17aa38ac8798d832446257c67d8c51135a40048768b95184e428472a8b631f853db60a78662968733ec5d98b4d0f6a35d44418d7724062f74631889710762f5471590f31b0637142798ce715a649e44a58b631826053c7648fc3161638145ca8c272512266430e8b43225933ee6e290b7029e3ab450e9002a47b478c5de9151247a03f40fa80d919f542de85b8e250cb942de85b8b4d1ca620ec7b68bb31106225c3da87cb0cba3abc5d18e2b18c6053c7708b331f8635d46bb920321e6306c4af8ce921c635942f784e9109a2cfc6ca90a1184e2eac72b90511332369c8129295118135965d98883112e1ed43e5865d1d5e2e8c7158c631dc22ccc7e18d751aee480c8798c1b12be438c6748e5310763db44a58e552142309c5d5905120ae21346b250b79eda2ecc44188970f6a1f2c32e8eaf174638ac631814f0cc63b845998fc31aea35dc90190f31b8a42dc64d894b13324a247109167238a257c4618ce91caa402472b90571b5938865a68e5310762ecc44188970f6a1f2c32e8eaf174638ac631814f0cc63b845998fc3216e252c6ba8d77240643cc6e28c9b13324a247b68e2123a63dbc4268c5f167e415c94b8dac9837394c41d8f6d1766220c44b87b50f9619747578ba31c56318c0a786631dc22ccc7e18d751aee480c8798dc519ce43244a5884d13322cfc9449297183547162f891c51c42474c27c91849edb053c3318f6d0cba05246814f6d9766318c3da8d75110635dc90188970f9619747578ba31c5643cc5ee8d83029e198c7708b331f863dec6e2883b1ca63db468390b71936252c4cc884d16164a2459f925f252e3bc2683cb4d1eda2ecc63187b51aea220c6bb9203112e1f2c32e8eaf174638ac8798bdd1b06053c7708b331f863dec6748d071eda33a4729883b1766318c3da8d75110635dc90188970f9619747578ba31c5643cc5ee8d831dc22ccc7e18f7b1b8a339c4af884d21c62cfc7028d9524562e52683c94b1616341c5858e05172a309c86b90a1133239545c4895e9a0f38144e78e869de336448668b949c0b26b46288ce921d93db60a78dc51eda054489d4f6d9eda394c41d8bb31106225c3da87cb0cba3abc5d18e2b18c6053c3318ee116663f0c6e289ad18a238140a78dc51de20bd468382151b8a0d841c981fb19923a3c929911100e2346c18d8ddf193a43148b14ef1943a400a702c9cf253e252c92289991c0a26cc7a98f9ca48b198c92290249edb052432f4e05a52e21346b24dad9b5a43347024c1f81fa47ca62fc6630c72317c30092790bca46b474b8c1f1eda16747784b898cc618746e28b8908d611b475c8d0b091e3c825c4c6631b8a2e24300861d0cba0854668907d196213dc27885ed0bd230a48968ca90a7a14fc2a0862b18c22ffc75d8c9916ca00e47114f219e4230728ecc0d320e205448ec4f319cae3d944d98b349dc321348274feb8f6a21347f5500fa01e31346dd4bb3969a2ecc6e28ee11e6142b613e803521592ece8998b4ca3fb38ec8fe4d8f941a31444d690ed1eae42846138d8ea45742846134ca5a3320c6c6924d8f9eca3c5a85dd057217547f67ab8f65165d3c5e5068c811e2e403c8fe8d8f194a2e126c9cc511ea636c46c9922b176536ee5068c811b75306e6138baa9f3b28346408f171e0a3e7259acf53172a336684d8da11b4a2e146b88c811b1d4a5e92f92969b3b320480290d7189e38ec7b28b951b3a36945c28d711b1e426c7a989b31cae497c6ca894b12be17bc66c5003941a3204597d00f1e2e3e766d28d8f1f393c866488b429adf36d451950bb9eca2f3c8078dbb9c9e28cc5d9cda119862eca64fd0a11cae327c8668dba9b2331446c84d4988ce35226e2c14f1b8944a64e78f6522523d4c4d98e5720a22664847905698d707ac6db4d038cbe340c63590bb205541b65d1906c97672ecc6b78b84987330e47904c9f98a243d2869d2852471441628e85850ada46fc826910521a6327a7aac4bd1ea936ee7ab8f651b75423e2f7908f09d23b7c59751d58ada197c0a89073213a47545b790029ff321347fc5129a13636848fe8b85194a44a46614ba78cbe41345d38b35167611ac60d4ff99ca63fe26ddd00f1e2e36ec6c78c0496c3055c32f4b6596ca2d847364b4196822d1c5fd4ed39da6197a74cc1031d313fae6ba8feaa10b421463a4cc39472330a6b9ca371ae536ee51b8dba9b1f28dc6614d939426288a6daca111b6940164aa9004976728fc5d951fd947e47f26d2ca3f1b49) (q (ReplayFast.packedGroup 6 0x273c4268d6b24d24a2c6138f65172a400a673c1570cbd3d6e32f8f5b02ae37140ac913a9eb73d6c4cc87b51aea2ecc4418d7710762f5472688c3211235ec32f90131b8a26b40aa8c511ca603dc9108ce71bfe252c6038ec91cf644944e791f3109a35ac9349289184e3d945ca8cb3143a400a659cdc519660a147ac51f3860203dc6e292211bfe13cc7b6837f050e47cc7f69199221215727adc65f20263db47da8f5b0cba15b48105269a50a49a2561cfdb158641ca825c65d1eda41346e2904b17e6180432085e30bbe13dc6488d631f753c6632f84b7094e34ca7dec0471f7a0c8c78c4d6388b6358a8d5cfdb05ba054472191ab03ce46047c18ae920c205c456e8fbea027404c6e2903b02a244ea81dc65d1eda404c81d8a1d0b0a2d041bf8e651e2646fc8b58b9108660124856836117c22b348854f139e262d0432f903b143a0d841bf8dc521920a1c6a590ff19493c4e7328b4106fe404c81d8a1d1e263fdc1b082871d4539965a082dd1cca0dfc81d8a1d05ea460c88a4b41a02619747b68dc5168244145b04e65a02619747b6858f1b8a39941fe829916c212f48e592111c363e5481a91030a0210cc5be8d3f215a49d2809cf6d1b8a404c0a4915ca027197481d8a1d1eda0e3480981fb06c2432487f81570cbe12f41bf82871e562c5c60380751cee440c62a827923aa4662809c299207628741c682f52156432488a503ba076404c57b8f711eda371433185f10b0a44ec8b3853109163e045e891c11f0a1584651836905063a8a7b8caf71f6a3db257bd0131eda19747aa81570cbd404e809903b1b8a054489d5013a0761ed432e8eaf0f962ecc441883b202635d46bb8ba31c9a3db46e28c8117ba2bdc4e78f7113323f4475b894b1b0a30948b5895f19d2362c63290951caa2f8c8008a0d193d3f4681d865d15ee3dc44cc89cf17661ed46ba88831aee1f2c7578ba31c9a37146408bdd0cbe230c8448b9b18ca3dec7e8894b1616307c81d865d15ee3dc44cc8bb30f961ed4757883b118631946ba88831aee2e8c72690891fa2252c9448b0b17ba2e6c7bd8dc5139e3204789895f19d239545068d911cae3d5c8668ff92175307e60f895f19d239545068c9ea2d73714300916a984b12f42c283fd1f0a3fdc27c8c251866305c7c94c1f8cba3dc46e290212442307c70a4af78cba40ec57b8ea521f63db425e828f05ba0dfc6e282f51cd20ea47b68ba70cb939a68c1929917ce445401f8e411cd143ee81d8af721f63db432e8ba7217143ee14782dd21f52bde0ab865ea17319747b684bd051e0b741bf83fd253216148df9103086642b2752d03b051e0dfc32e8f6d07fa163c75290b923963e54024843305ba42b494c4ea59d4a197281dc7b51aea2ecc4418d770f9619747578ba31c9a3db46e28bdd135a40ec3318c5115ee17c46fb88c321122e6c61c828305ba3db481d866315ee371492485f10c763ed491091bb17a2343c6518f8125323e6c1b490fe9873273c61c9221133231bc611895f244644944a5928b19d239546138f3095ef2bdc4af8fc92076197475787cb17661ed463287b51aea2ecc4418d770f9619747578ba31c9a2f7441d9013212a2f8c6c18ce91332314433189ad1eda37147bd928b224a309c5068d9920062eac72b8e55169a252c76c85ef1dbe13a49338c1295ef33a47e489991076314481d8663135a1ed46ba8bb3110635dc3e5865d1d5e2e8c7268bdd1b8a2bdc1418fc91eda37145a1921516992bde4e78af71896230c4a58c6521122e6c7fc8ec91b393f2681d8fb51ed940ee32e8f6d2076055c7a74c399eda371432e9249187140ee6288ce9135a1ed46ba8bb3110635dc3e5865d1d5e2e8c7268dc517ba20ec864895f169a40ec4cc8fc9118242245cd8c65194e3fe4911928b1cae449461389b317562e54894903b133243244af865d0f6a20ec5d987cb1d5e3f244608c651aea220c6bb8ba31c9a42249458c27135a31445ee8b9b244644946748ca71cae2eac5ca89b31b8a3fe417a8f3f141a36ac8075129939e44a47a9929f2136415c6c94fc9a07626645a690c912be1ed432e8eaf0f962ecc441883b202631444d68d751aee2e8c7268bdd1b8a3f244e78c65212a2f8c6c19223251644946138f65172a3c5c7e489cf133219746288ce9135a371494f894b1caa395c4d98f53213636ea81dcce92192257c3da8d751766220c6bb87cb0cba3abc5d18e4d17ba37145a68f6d21ba40ec847894b1b0a362c4e7883b2026319484a8e5517c6438c6c7503b969a43244af865d0f6a20ec5d98c5119d226b46ba88831aee1f2c7578ba31c9a37145ee82f51f9223048448b9b18ca329c91190e3207642846138ff91e7e41445d58b951e2d3cfe82b8e8b21fe36227e4c1ad1f914326143837f1b8a197430084f321922b4c79f8da923394326143837f219246766e292272442339c8ce4b4389e637146738fdf244e46761a9919320224662864c65f0cba43248ce4ca78cba1ed441d8bb30f963abc6328ff91b293db67b6814f0cc53db66e28f6d0a62329a7b6c65d1c4a053c5d98f6d1106225c7f58e2b18c61ed46ba8d77240643cc5a1895f19d220ec0a488c11fe242dc0a89024a16f438c4cc90d7184e2eac72b8d9516c640225a1c83b1766318c3da8d75110635dc90188971fd638ac8798f6d1b8a1974673894b16c6) (ReplayFast.packedGroup 6 0x40146708e3b1eca2e5492e8bb70ae2252c94b8c8ca4bb074c83980fb24ba053c3318f151f5246648c982e905ce2bcc6174f15980e3c5277dc1511c723f6c6f19073170e0b741418ccf01f649741a5814f0cc63bec64b812f036e2d2277dc2dd05064a646038fa91df538e63da8d750cba053c0a48d9f110635dc9018bdd118242246c18c63112e20ec5ea8e2b1fe23dec4d68de3133231448928e531b8a32043e58bcd1d5e42648028ce11c7638e46f1907301f60d2c667828305ba2e1c6798c97025e39cc0db802f02a22d22679d07324ba378c16e8283029e198c0a49299180e3e0c839834b1f8e05b40b9823f1b9138e64e78c4b1eca252c5ca929713663d4c71c8cf31b6138e671c90fd1ae62e146b88ccb141a35ba5a4c1bf01a641cc6f6812906aa052c0b68b491db5378e0a781491bc6197a706d0730696497416e91651c1a325c94c4de38cc6371432e85270c3a378c8f88f3ca02744cc32f4bb3943a32e2727ca0d1c9d32364d98f531973426c5068c8119712e0e83980fb1706323473950df8606437a666cba1199941ce83986631766404c27e82151f092ece3da8d751766220c6bb90730cc63fac7268f6d1f6a266480984fd1b8a32045ee865d135a31447708ed921de3da48158d150a7614e430a884d10762ea47168e971ca635ac10a8bbd0bfe257c94289cf129631e467492391b0a3b248008a0d224a435c7ab8c271eca2cbc7ce8a1d1ea6453c4d987cb1cae319472a4ee18cbe03dc32f8f6d20e6198c6e2863b202613f47708155039e303c5b98e590be23e6c8a191bb1d3247ac2348d0d245e07f46a1859b1a893966809865f17663db48398fb51dc205546078215139e33a43da8d75110635dc7f58e4d118642246bd8c51135a26646e2883b0362394c0668e5912963b2462790131eda41cc7da8155181e03340d88f09008e073c3318dc50c76098c910812106a632cc06f8adb18ae0a2c2cb8d0c989f257c8a78a1d189e21346b592689dc3404c10a89cf19d21ed46ba8bb3110635dc83986631fd6393446190891af63db47da8c51135a26646e2865d0f963b84757921b1ef637ec8928c271eca2e54688916718de257c4a58e551cae26cc7a98f9c9a2319746e28f6d1a22404c10a865f1e1206c47fc895f0c020994131825d04c248848108f4b244e443c6ff85670516334c25d8c07057604841908ceaa44f19747b690731f6a404c6e292210b12489c8108f4b168a0d4c6ff90970516301c56d8f0f1f060344651916e9ff320ec5d98f6d20e63ed43da8d75110635dc7f58e4d1186422432e9013042a26643e58ee11d5e486c6fd8c2718a226b46bd8f7b224a273c7b28b9519d237147ce8f531366395c7fc8d949a87350c6a080df1f212b6e08a8adb046608dc7c55073a02608641099072989f4a2c72a8c4f1cae26cc6c090e71669404e8098acb159e3db47ad865d1eaa3d3c6e380cf097a05447068f3a9eab19747b68f551e113d6e0a4865ea0273db46e2865d20263d6c2f88f4f039e4854331863b22ce49248dd8d0d1a1e011c7c0848b1f360c049208e3306d245447de812103fa037c79a859b1a81485632e8f6d1eb6055c7a74f5ba0263db46e28f5b242a33fc32e8f5b202646d4023916b1aba3adc833827d20220c041a98b771eda197488f827304de07f41b4918f23ce43c48e1846b08da3d041f28e851e05419e809830120cd33fe3318cff1db20a2c29d8539175241645de8047060248b47495067a2d6404c0239067209a3d6c6e28f6d242a442a6aed16b209a404c0238dc51eda3d6c90a8fdb05fa0b741478d5d17ce09bc745901305fa011c8b58dc51eda3d6c90a904d1fb60b741478d5d17ce09bc1b48ac3231a07f46a191b50cba31dc5b58b77202237c41a98f8d21e2470c2368f411d0a0f947964d5d80ca4604839516ba09a46d46e28f6d1eb64854809828720b245ac7ed82dd02b63572826c65d1eb63db48da8dc5209a3d745de904b0ada404c5f5851d008e190490a9067229e055c7a3922d23720b747ed8287180e2dac03282af03ce41ca8dcd1b917d2476c816845b0b0642fa916d22d21fd46d67298dc517663db47ad92150cba1ed46ba88831aee20ec5ea8e4d20260a1c8da895f229e33a40238301143a419c0ab88c11af642244268d8b1ad649a48718e0518b62ecc44187b510762f548098f5b1b8a3db48da81571182394c4268d6b24d233a44af8d751aee35ec6c58e4d2112438c8a78a1d21ba423c8098dc51fb636248f191eb03ea41ca6c4cf5b1eda371480991b5008e0c048a78d8916ee2b1413e9011231a39041a981fd23ce43c427d84f90aae3a146ac9082a11f273c847894b1caa363a62dc99923324a2c5bb827d21fe309c5068e4104e63a2c6cc81fd129640448f38e551f1a43c472b8f411756316c78b51b5850e37147b692150c0213cc82c90f101fa37ac0ab91b5180e37148f285ed09e649e482c8ad30c0219747b6856d1bc62e3c6a3856117523a147f685870af60fac6848f1900ea310c9069260a36b466478791b503d2336c884855c9eb737147ad8ce702a244ea7adcf5b0f6a35d45d988831aee20ec5ea8e4d118642246bd922312be404c7b68dc5135a3144729914f143a339c7bf8999224a47cc6e28f6d2026339c331863b0cbe03dc7bf81cf187a39ec14183a5073e46ac745917ea3e7)))) (q (q (ReplayFast.packedGroup 6 0x162473c91830ab1382631d8dc519860e5c31e84f31c1246cc651860920aa2c0c0678f1f06a646da581cdc522e6054c0aa806701ee06cc3308ef516062bac73a8dc716d6430406a91130056373c6914aeba2e6019c0d9817b058a2bac5719019005639e405851b38c7637146618e090dc6053c7b583971f6a2f441758dc501ee46cc8ad84f31c8e03dc17591b300ce2d441628dd1192a0d4c8a08f09180d2d460d9901d055207ac58781731c863bd45b78cb10b3e2d4489f4e479b8a019c3308cb11cea45047238c0903d6167c5a88c1316de079c7214e479b8a19846e38b6b019e03548608e471c91456e1a990a5006e35340b9915aa28303dc0d98b03228205cc8c34e098c763714371814f1f6a40be17581e9232640bc8d951b78c76330c33084f31cea371c74e50ab8cc242ac8db8dcc960700c409990c0991f0b846cb4f6b8c76371401b863b0cc2371466181011ed6323c5818e090b122b0403381b305c23d842198ecf043e3b5402481551e452c0e31d8dc5191e3dac5818cc30366053c3308fb500ce320c6478c4b1d3d320e01b82eb0162320c1758037249a2c645fa4c838b12320a647cf6b198618ec6e286611d9e323a7b5c15319852c0e31d8dc51986033c08081b30cc2055458183411ed600ac8194b0381aa18ec6e28cc322e6033c03381b3072e19840aa8b0302f6328c0808ef5198a053c3718f07067a16942268b070c760d6c3304b079c8e390c5b7913e9607371406781010366198457d8b03160e305408f802b1ed63c1a60ac341067e3052662c63b19860e5c6e280cf020206cc3308cc51fba2be41a0833f023a34840158dce998b37140aa80cf020206cc3308cc5020237140d98341067e391c68f8b9f1c853316662811b1ed6390c5828bc29b9f07e47215015a02a047457c8d229de719841ad830f1de5434e86d90d29c130a0c17083ab1c1208c41178e42a14b06ec8524cc38dc6330c32f84bd22be3552661c63b1b8a330c0dd863d0cc20e5c03382e10506373c04682f9243e353c7fa90f92462033c7358eeb01fa42946584dcf99861b8c32f84bd18da18f431d8dc50cc218bc1cb8dcf17ed42961a980371b913bae6e281bb0cc23bac77a8e749b9f00dc32f8dcf1aaa06ec6e8811d1a9a033c066834b180e4294279846d08d642c468a84091c3a304c63e50a580620b8403381bb1582380c8528dd705aa3b0462e4bf78c76371403382e105061b8c32f84bd1aaa053c7d78c8699871b8c70950a5806242927c3d28b1f0e435a8fed12523f9393e81385a49b2b36546748e569ae335c47278cc2a49b088c175924d17ee017405880b71fde3f8a818c9ad18a240c2641c037036a3b3c175806702a6320c8fa80b108663b540248dbd1c85320e0a98c8f1905411e8238d79029e198c32f8dc517aa18ec243913120e645741af821721fe0c048908ef722ca4664023865d069603ec09780cf164231226bcd07322ba411c18082171af207d45df8e4297ab2f54712865c97ab26b4628915d12be33a43da883b17aa35d4823830120e6085c6bc81f5029223049288d8b246a3af48448c472146225c80988831c563fc487190ed0cbe3f6c4e7814f173228746e28b9522ba257c3da8d7510762f5491a8ebd208e0c0483982171af207d40a488c12112311c85188972026220c7158ff121c6197c7ed814f0cc61974674928b214226648e88e54972b309c7b28b9516c640249228d951332395c4d98f53197147462b6852723a23c444a54fdb9fb63272823cdc51902411c0a4915d1afe44ac4af89990f6a35d43e5865d1d5e2e8c91a9133110639344609089029e198c611928b184e33a46bd8d8b21c638142588c6d1ca6213482790991b2a395c5d58b95135a26cc6288a0d1e0a45746bf90732256053c331865d096231b44d6899919d2257c8998eaf1182308c4418e53109a413c84c8d951cae26cc3da8d750f962e8c91a8e4d21124a2c6138bab1af6362c8718e05172a314407d835f042e43fc6e291f722a6287465c8c4d1b56415c2b88d491876469a782c9cf1ea63c145728db51b6231c482b4d7fa0e645741af821721fe0d2c6bf865d029e198c6e18c97180e371431d8fb5208e121c25e916522623c2c8cc8f0f1c1a01945be827903de34946188c8900923844210855d1c023284216831d08b2176c7944d7f9afe273c8ae895f18c61ed43e5865d10762f34757889720da49ac89988831ace3f0c6ba8ba3246a2f64729928f21c628349258d83244638147ab924513324a2c6138f65029e37146408c5119d226b40a488c12132365472b884d13663a9c7a98db119f949160a792450cb949ae0a4865e9aff197475787cb0f6a35d45d1923510762f649258bcd1ca64a3c6c1915d2446257c8398d7f24d6438c7028ce9169a44cc81c8d952142309c5068d99112e220c0a7866318c631446e289ad232221348a98da7143a41444d98bab197231346b48dab1296266427485ef1ffa133c872861d0a4e344c8058dfd0b862d4a8aec1491b8a053c8ae8dc50292197c6f281511c7201cc0e98de320e603ec1a5814f0cc63bec64b80d31a3606dc0de907102d605b41c8905d1e1645dc57e4efb9df6273c71c8ead143a1ed46ba865d029e05246cf88831aee480c5ee88c12112360c631889710762f547158ff11ef626b46f1899918a244946e28b632012) (q (ReplayFast.packedGroup 6 0x46a4246848f18523b946ad8ce49c873714823814f02a244e280ecfc70cc5486630e90df24312ece5d98660a167019c91b8fe09f3f3e7c8594c6ba39e2db61af8b6c9e1b14ec1458f0d18d64072852c5f121493006818909b1f3a287a58dcfaf163647b2898c5310cc547be331848723de44c47d74ebf82a2342a859cc8b2165486624386129ef301240208f79243219ba89ec66321be44f28f7c66321be47ba5c9cb930cbe3afc5c9865f02ae437c6008b930cbe054486f8e42980305446518c00a1870d4c839902b006e430a721c06702ae390c7db8ca9246d2e4e5c98d33208e12f4243913906ea44dc0ae8b829a67121c8b9806721be459424384bd1a660654067817a97272e4c24390df1f4a19840fd8487097a37148b98d331726019c06a83611f52444c68e8b93090e19847e5853b0a722ea484e8af502aa37147ea8fe09f4b19841c68d0e9a6706fc0d98d32972719840fd8dc522e6198406a83611a46019c24390df22ca06ec88950df872e18ec37186611b8a053c0fd90df0cbe45cc1b0806717263b4c7d28afb1946321a7d2c63b141a3e9431e90df0cbe053c8dd88c1109a39bc3718e131ca620ec25e8ed318da18dc1cb8f7f0c12321a7bfc9cf1efe257c4cc8dc522e6220c5d0866117321f2c8428e4d2112436c934928b184e3d9462889ad1af6488c8928f5706c207ec50f8d0b16b63bcc8fe909b15b23d348188ed51b2a01246b08e8d0f6e10242af4ef38cc20d840fd8ef3191217742ac4afba226033c6918afb02f53f560f39206a1bf18ec6e2806721be198431e8fd5035a39bc8dd81fb0dc60e5c1b084bd1d9e373414586090a4e14e429d8ba909460bac87f902f1b2e324c1c1838515c23c245b585f1230a03542268e4e9b9b18ec6e280670dc60e5c6f38dcd1cde46ec31d866106c243fc0a790df180e3ed46e282eb1bd2390a6e6cdc522e606cc330911301aa3732767c63b0cc2437c7678e42a1bf18ec75f8dc49fab18ec6e28ebf1fa93b5676a90df084d3f567ea8fa5118618ec6e29173110639bc330863d237607ec0a78a1f0dc60e5c7da89991b160a2c30485390a7628348698ec3178238cc2f88cd5230a36dc8c78c53089a07ac06f85a518123acc8134bc18dc618ec6e2863d029e3ed41cb8661237639bc6c5902f0c122f04869838507060a2c7844ecb9d9635dc62889ad224a3d5c674866103f6257c50f8e451f9a3b2c6bb830105fe1f2c6c68bcb21b639349349089251639546138e571eca36827e6cfcd195a2b5c72f8ecd241647f472690d89e1300dc0d981fb06c23c2407b90ff1c8a41945b582ff18123e7c8534ec3851631444e781fb12be26b42748e891d8621341b4883b17922e645d08e531c9a35ec3e590892446436c89292691eae4a2c61391fd1eca28bc5188ad921360cf49009031185a374c6ca50d385d637125e0cdc505d6365e6e280671b2e079c7214d8b8c7637140a786e31a16481c0f38e4297a7252c6748bd31b153f5631d86611b8a3b3c75f8e4299130c0c6448e8d008a2b5c7f78fd4972718ec5c98dc49cdf085c7374b93837e06cc6364e6f9cde0a2431d8661072e086460780db17262f02737c4fd237639bc27e863b0cc246ec42691731106434c8a787ca9cdf39bc66692229cdf28348b9863b1b8a053c7bf82eb1cde093c4b982ff09fa1b8c0338c6512963bf411a8239054a481c7c18de7070a321c6f98e3320d2197a632cfa5029e3dfc31d8dc50c7a46ec62889ad133244944e78f570cc2257c50f900121ae309c8fe8f651ca62b6484d90311cae39546328fa50606450c23484631f2d3336426917311062e846668b9b1b06230c726902b1791434e5d090851c9a4224461902b1076394c8694c6586021f2c41d8bcb11060c0c7d2814f0c763714371884d18ca436c3db92690ab2230c2ae8609190e12f420484a29cdf0e5c31e863b0cc246ec0fd8e6f1f4a053c7bf8c51133213f44e7895f135a371450f86e306c2019c580863b237619841b083970c7a07ec7e69087007e1af41364b01a3fa33a435e82eb21ae09b4800803f1296301c77e8235047608e406a82a5240e37346f38c87160238cc821865e9f4b0854371863b1b8a3e9432f84bd22e606ec1cb863d050646ec17a866103f60d8456b918b1cde2c7c8558fcd1e72053c6aa8c8700ce328c8894fa5a37618f431d866106c20bd40fd8397050639bc7e68fa50c7619848dd82f5175e371456782251c852b3e5678097035639c2567c3970c7618f414191bb158e2b3c8558b0505ea19840fd8e6f16560cd406a8dc523162c9484891c69f4b085479c5091812e07140e890911f493ce68c58ad71e7138ce29d85391c653686818909ba13636846d28d71170946ee8dd8e790c7637146618e090dc646ec6f3815323663dac2f88cb108e2118c03380f7036618f43308397012e0b8464781eb0b4632ec5e884fd192216245b880371d3e079c7b08f230866441a5e8c3970c7a18ec3308cc3236617c47048f6b1b8a025c65d828300ce053c8dd8bd105c23ebc16086e31bce323c0f591830c6e3e6c70e8e7515823714018802b1bf22daa560cac11fca16242b08ed5080e14247418f351c6539e627985890ab137e66fc8b0f1c8546ee8d98f6b0be232c423191ba997713cc73a8cba9c13053c7da51b38c763714279814f2366328c3048fb51c12) (ReplayFast.packedGroup 6 0x394c4af82891fde303c7f0804511823fc48718f87184e3d9493f917318c6220c44b90851c563fc489d89cf225e2e9441d90db213236548188f9d176617745d88558a4ff49fc50e900306be3c9411e901c98d73ebc63591cf1ba200fc8fe8ce921ae4a2c8008ff112962304694929f0cc534a66948fe0a3fb47f450e83611d3a491a771cba122e644f4901889718c6490c4268c0b006e273c8c988831ca62ed44af8661143e0d8406e8ee30f96421471590f31b06488c81283931a162664651806705d6384c7d38a0d019a375423380fd1076330486d906b1f86438c7c38b231c7e32145b58149029a39444608c0f21ea42647ab8d95219a3d9483881e7193a01147b19081058a2de405387b71b4e2f3c779909aa0e3302c9038d0a9bab45cc6518fa7019a0bac033866101ba00dc6ea927f20e2011401f8aef0cc2037455c8e7e95df3bf45778cb516362b7c6074b238cc207a40f88b2295df0bac5b58c9d15de079c151513d939e464c89e4c0b9b8a44ec8235193976a05446339131208e0a2c175919300ce302c88c8ba917a62db41af80fb1baa45646358b6b1f52467a5e9cbb52262411c4af917318ce0a2c605911917523bf45e9894b174221340a882eb232628340dd8c5100ce26b44cc8ce911062dcc5638acb1a362e4c0a480cf0296421c74891131652480c4608d31029a4294651838522ca3ea48448c0f231e178c2d2900108e6435c41d91fd19563b2a5b9c15118ce44c4823828b05d6019c6059119175226644af8b7305d62dbc5e3901f03ce32725b9d1a316e62f2486f8ed322ca057c8594bc9979240ac2f884fd1e1a463c5f24bc9912e45cc6318a0d18a226b477e8bd3224a3d5c4a58ba119d2220c5e48e4d1c56052487988c120023fc486b8e55184e395c7b28c00976b2ed40a89024976b2ed459b901c976b2ed42368bc706a6379433080dd02a248a25dacbb5208e379433084f319ba0d4c1a783510bc2499c73a80fd23462b9c06e82831c323bfc75f4cdd966e2ed48238cdd037600dc1758dc901a2414c88c91a31852345c06f922989e637943308bb5208e2cdc1759053181644645d492290516464c7168cdd006e06ec6e480cf00ce1624810803703763724067922521be3b4c8b291831e3d48961c98dd5042a41c4912824500de4582810d0211c7a3ab403390df1da63aa48b281ad081234e2756cead0726375483892a1224d414e66e8037037637240678ae7042a0534141905303ce43146f58173253137962798bb5208e379469b907f22be41fc3008b3709e62ed482382eb0bce45ec573828b042e49f46f280370c0213cc87881bb1dea3b5c6a68cef02e645d269bcd371fbe46b407e8f8f22b60a0c8af4b37976a411c2798b370bde32c49338edf22be468c8954b3782a2162483f8b3709e630ac63d915f176a3df467c904705d6019c07d904518d20da43308e9f035a34146be8cd30726037474d90711f4647825dac15109e644c45da91a916b241fc8958efc96b313cc5da91a92262342c03385810ac22d646518d0f23da0e5c6df8eb119da46c4839913b0cc206ec176907f1f4e033406e8e03080a101c2048ded20e201d46848f3320fe13cc70e8ca30cc21604235846d01fa40347bc859d1ce93de601b8121025201240888f79084a2c545f792369e6734c46588f3301ee37fa799c66101ba00dc0dd85df196248a46ea92a106a641c458a807516d638f403584249c0700dc74f8e031e663e2416b91c8a0e713cc5da91a9226246c470951a99b8a46a48394e3d9c7a10146954b37966e2ce459d8cbca11706ec099908a9a5334a432e4b1b80ce2c6c331501d829240725c9d0731726198a921c84d22e6490a5d0c84d22e6220c5d0512b8cc644ac87581511b8d3c367868662a1bf437c331502fa05e198a769ced30cc531ee63d8662a40f481c3314f7d9efa198a8cfd19f0cc53aa675486629afb35f4331515fa2be198a7d7cfaf0cc53ea67d48662997b32f433151198a72198a5dacbb50cc5302e29d8662a3db18d43314c678a4e198a6e3c36901fa45cc0a78dbf1a16328c03382e11f4e384c0668283029a460c58d8b6b1b8e319c01d8b6723da302a923ccc124fe03f46698d049a5306cc02d808f1a5148de91b80371e373c6c9234e7f8cc239fc88c4c299852198a83fd07f1832390a8f6d1ed161e3272709c0cf02a2379c7d3507fa0fe44ae1418e4300ce0b848958e1307063782709ce431c2604cc5648ac51dca05348119139170e333c6968c8b1bca325a6f0c2c30551322e09981bb068e322c6f08fc11cb534b617082f1057e03041408d2c9c270a0c7098ee51c86053481191390b1244ac0338b8705c2333c0a48151193a3f1c5ba90f722e61aa40a881bb00ce03ec6e882c3057e301c06780d302f6328c5988355235e37845bf91d900ea2c22598c0d3019e0afc16180fb1c3245645988ba51f3d43de1548de70a7643da89cd13905063b945c3821501f60d7c17a921d007e32740fa8ad1200e09d40698d1b164e386290ec35f243a3272709c14f1c26390c90c82e105060d2c9028067090e437c8b291ef22ea374464bc1bb01f6325c8704e139c86019c24390df1c26025c68785390a76381c86a52198a4e4862772ce351c8544e60a786630a62054472191391a1e19841cb80dd1c6a39fc64e51a989b6390c33191390a62))) (q (ReplayFast.packedGroup 4 0x405458280fd2186178256bc2f503f6085456b839305c62dac832806100de0b5c8cb8aed0161379e03382e31bce05ec0668e3517ae3272812c15120493bf66e2866122e613a477e846b08da468c7448eed1c2633245b551f9976a411c3308ee306c247e28c0d0470376371283fd07f1dc5411e771907f208e197477191811946370427d84f90aae44b26e0d02b1b8205446435181a302319c0a88f72a3033b8c823865d00ce0b8c14191811c6a3272823d04702a244ea603c5e11dda1792823cee3176a411c83f8e35180e119c2f8902b178e13e42ab9206980f41fc823917300ce0b8414182f51b8211ac23680fd2346384c10a814d180e3bb484580cd17722b1468c8eb3231a029c5868e66980f301c7d78ebe9b8338d483f80371b8213ec27c8557240d37062f083531b82079c6d14dc19b8205345b35207a25a481c0f38c9c9dc70544771913b135a273c8c98d0b19462e848b9913d2406225c6319243109a302c0dd803711062ed44af90251902019c817899905d6384c7d38c51240e283406681e71e361f2c8428e2b21e6360c9118c6b22e6302c771913b204a28344e7899918a226b45d0913d2406490c6318883112e213417580372326342c0338e13205e481c0f381bb19463e9c0668f1b0f96421471590f31b062ed491191251eae) (q (ReplayFast.packedGroup 2 0x8543308067204a3214759901104fa079c1a9834f06a2301c27d84f9225a30a46518de71f4e033470f80b115aa446c17d8c10990b411c6e291f91dc645cc8c09025226232140a88de6a0570bd40fd902b09f613e42ab912d19463d9c8c18e13231940ae330839303f6371401b902b06c22b5c06b80cf1a46) (ReplayFast.packedGroup 1 0x149029e197c5da8ee3208e41fc8fc9173230237141718661205644c45da8ee3208e37148fc907f1dfa45cc8c0803705c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800000000004000840000000000001000a0a00000a8a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800000000004000840000000000001000a0a00000a8a00000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800000000004000840000000000001000a0a00000a8a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 51, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 219, 226, 229, 235, 250] 0x40008240800000000004000840000000000001000a0a00000a8a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
