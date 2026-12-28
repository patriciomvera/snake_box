import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea15429815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1131c7)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c29847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da374668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf61742d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e23445883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x102a03) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc54831)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x105139) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043f87d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2cc53897)) (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x114197) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1942a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x10215d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x18e31461883)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10817b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x109153) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043f861) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f19b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1101d1)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1101d9)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c7)) (.fork (leaf 0xda19422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x110197) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18628c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61742d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1161a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13623445883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x104a07) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb215c2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c457891)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2022043f879) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1181df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10716f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x117197) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10915d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220430841) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x102159) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a17b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e22c457891)) (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2022043f841) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f89b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1922a444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x10117b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5582f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93a059c5090a2202cc2a2825286870d241a14429829614ca211c1f7054910863c487ec883b09dc3bb87ad0ee5106e0f582a888330aa45ed82a2882f110421e825288232cac56f8b68881b002457a8b4d16dd102e4ab8c3512b5100e5378a7104a10ffe4b3896104a90fd626385f887e7136431585ec87cf28a45198b9287af278c1eb43e5943628545c943db87de0fc412743d9847626ec1ebc9e704a90d0e1a1824e87ab2e0c31580a104ad0f363fb8c1d0fe10f2e3868b7f01ae0f2607e80ff04a50f165c1862d014a095a1e1c62d0bd90efe2f683bd87d60fa412743ad970609845e3825c872725645c2423b936e08ec4dd438387be0f74127430592fe0c121bdc3a30752094a1bbcff120010b8e1718e5486eb0b8c729437385c639421b8c2e31c9d0dbe1718e4c85270a4c6b7436b852635b21b3c2931ad50d961498d6886c70a4c6b342cd859a35821afc2cd1abd0d6e1668d5c86b30b346ad4347859a3562168c2d11a850d061688d40866b0b4469f433385a234f2198c2d11a750b7616e8ce8865f0b74673432d85ba3392195c2dd19c50b3e1678cca85ab0b5465d432985aa32e216bc2d719590aee16b8caa8533327414c82bb191d0c9e14c8c8a864b2df447e432396fa1b7a18ecb790d89053e5bd814e815b2dec05643099702029c25980f0860f2654182ca3114110bf63fb8c130fe90bd63a2889685db0f9412742eb8f061fd2174cb850b4e0c7c1ca42e784ea1c1c4c5870085cb03cc5c042e39c92000472542e190ca219c434886b04aa25c44ba8b9280572e04078802b01e90b66044807e85a729cc53a825081571c7c0558b8285a334dc13b8d38859b35546ab814d8f1e05345c142ad9a8a2efc6a342979ae205f46b942939ac609ec6b2400b99da002c16d82dd1a3e0a4c66d8ce919f2002c6908cff1a110a4e6888d0f19a22edc669400b85c20b8c16e8ceb05b6337416c8ccf05aa33041698297055a0b34168829300163ffc7fe8c508017002c62f4293852631b2168c2d118ed0b361668c84855b0ab464a4297852e3292169c2d319650b8e6768cfc85c333fc6864299853231e41378c7a85330a6463e42dd99be09e467042db859e0b6466642cf85b60b7416782bb0532327c6508c99191a323c6448c7d032231ea16ec2d7195d0b6e16a8cbc85b30b6416b82d319610b6616a8cbe85af329c0018ca885ab32d413a8cb685a70a5c1678ca2852f0ab414b8c92855b0b341568c82859b0b441668c7485a30b441698ffd1ff6313a169c00b18b90b461498c6a859f0a5c15d8c90852f0ab414b8c80855b0b341568c72859b0b341678ffb1ff23132167c00b18b50b361498c6885770a5c14c8c7e852f0ab414b8c70855b0ab415d8ff91fee312a15dc00b18b10ab61498c6685330a5c6378299055a3fd47f98c46855b002c62a42998526318a14bc29705323fdc7fa8c488533002c62b429798ca0a4e5bd8c6080172ddc629400980123034005428d8012302c005428b8012302400542898012301c005428780122ff4005400780122f7c0054005800a2e8c003427b800a2e840034279800a2e7c0034003800a2e74003400180022e6c001427780022e64001427580022e5c001426f80022e54001425596fa2de45c7425396f62ddc5c6425196f22df45c5424f96ee2dec5c4424d80162dc4004424b96d6002a124cb010015091e57f800a848b29440054243949e002a120ca4d001508f64888006847724340034239920e001a11bc8d9000508b646b8002844b235400142239196002a110c79b000d08763cb800684331e5400342158ede000a109c76d0005084639c8006841f1cd400342058e66001a0f4c72f000d079e396800683af1cac00341c98e52001a0e2c6ff0005070e37e800283831bdc00141bf8dea000a0ddc6f1000d06d6375800683631ba400341af8dce001a0d6c6e3000d067635c800283371adc00141998d6a000a0cbc6b300050646358800282e7001c357800482cf001c356800482cb001c355800482c7001c354800482c3001c353800482bf001c352800482bb000c351800082b7000c350800082b3000c34f800082af000c34e800082ab000c34d800082a3000c34c8000827f0024347800a82770024346800a824f0024345800a82430024344800a823f19f4004411d8c92002208dc6470011041e2e2800881df170c00440ed8b7e0022074c4bd0011039e19a800481c70ccc00240df86620012067c32f0009032e196800481930cac00240c786520012062c3270009030e192800481830c8c00240bf85c2000205ec2db001102ee0b380048173059400240b782c60012059c161000902c60af8004815f0574002408582b60012041c159000901f60ab800480f705540024079823e000203bc11d000101ce08d800080e30324002406f818a0012036c0c1000901ae05f800480d302f4002406781760012032c0b90009018e05b800480c301cc002405f80e2001202ec06f0009016e035800480b301a4002405780ce0012020c065000900ae031800480530184002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x446d428b85162d92398c955170919ee146867a81ab03545bf472f84f21cea206ca370819053e0a6814e815b02a405642ef80020bba390c0a916fa1c82143c28714a5102e2058b848e5b25745c2472b92ae2e12394c2770245130e14384c28e4f09ec3d0471f84ea01fa06bc0d716fd03460688b7e81a7034c5bf471984de00b219bc005066d1c4e14485ca80eb000c03a470f84ee1dca12dc25b1705097612e8b8284b309645c142df800e0b7a12fc25f17050e5e1cb8b848e130a345b4439f873e2e121cac395170900260048b6e81e303c45c0470184ea1c02343c7571701153e0048686866b152c2a78b90865b2e0c433849c85af0cd41968d2d1a5e34946918cff16fe04146878d151a0633b416b432d865a33fc6818ced05ad1c160f582b905551c0e1a68353049d1bfe319814b0d3d1bf65c082c7009a03c237dcda310063692269c4d3049d124e0308057092503d607a8b808d7709bc36b86ba85d71fec17546f9879a08643ff8254873327b44fa8b9280bf2e141ca83990622017c12946f795d62aea34bc697193518263048fc48deb18247e1432d865a346a346c68d198d1a163428cd48de72e0c05382c704ad1bc67cf85b51f411bbe2d7859f17211bb609a80bb04610eae75c83ab1d751bae6fa886d1bed1ba678489e91e151b9e1a78a0a8dcb20440f18255000a094a371ce2f057a38b236fce031c0a37d46fb8de917ba378236eceb912d23aea367c9ef17251b2e42b8b828b9b0ef42e6842c8d8b03445bf46c1863e14f235cc66905551ade5788aba8d6b27944f08b928d670bfc2a2850c8d631c34357cb7f01ae2e9406a42a782f60a9a162c5ad02e215e215ec2bd058a2e0c4628b808d5b0a84355c20d0416093a354c78d0fd91a9e0bd82a08d4b04e4118439b87362e12351c7c30f8a0942350c4cf0b02142234fc5b30ced1a7613786ba8d371efc3db82508d332b3c49b42db97061e14433885a85a3262c4c3825081f32e041728bb501f10b3e5678a630cf10b3621f843b17210ab675c83bb1d750a4e5068c371411002e156869905260b3416a8d5305a2002c67682cf19ea33fc683400b99fe0b6c6848d1d001634d234cc2971af90ab66c78d8d0d320ab46bf469985aa353c1af836b06830a5c6bd42d586821a641968d1d05aa0b6c68546999a660cb468c8d0f1a2234c46928bbb1a450cb616a8cff1a0d0b5e14c8cf085ab0a641678cf685330cb434c869b05aa0b5c34b82988d371a3466446998d0a335a34bc6971702326436d8c968d2f325c02a8c988d2b38ec0038e3c8d2739d40028e768d231a445c08f3b09723ce2348cf39096a3cea347cf9515b23e5a304cfc10c123efa197cfe1051a3f8a16ecfe900123faa16dc2cf19f60b7434282db19b50b3e197868f0d1a0b3a347c68519b11a366618b7f01263312345ce690642399a12bc25717051a265c1878d1162217a342ccd10152334a341ceb31d8e3b2475c8ebb1d5a2fc4751446797061e3445884668117022c03f4681862e0d3417743c790d2219c1ff41bb8fe208640dd825484331fb410c87f087830f1c1e082528cff027c129467d9e1227dc78543e183c6067a176c3e105d909861308b828cf32af46128ac4818b10b406284328cef0c7c299467594be29841284673970a12cc338c04f072907be0f681ef049d19be5bf803d01a519b65d882308cc7099c09882328cc3160c26885088cbf132428586578a8a151c12944e789ce13941274655970a0e6c1cf8bab096a2e02329c96f12f20952325c8e71432262459689b68c9326ec61889bc83af2e043ad81d70ead191e04180bb0a71191630284cf0bf1190e13482528c830244068463f93e627e412a463d84aa1c141eb89bc899b133455d463b90162e4a31ccacf157918de09984948c63151c099850c8c5f151c099850e8c470afc0b684188c3f0c7c5c2461796fe000c01b825501ae034c5d7823a8bd30c542a285d98a7a2f1429b450387a2140a2e4ca2b146e2e4a02ac0550dba2e122e3c07d04a511864cf8460805f00bc5bf45c58fea30443f945c390f22e4a2e0caa915562e4a2dfca6d14d609422decda91b7d16ee6fa826d1bed16e651c8a128b47237c4de40f781ee2e0228bc4c70a2d12f65a384bc8b333ea41448faa8b1f2f5c15044439e12110c7854577858e03e22b8c0f9170115be12a856d91ca26fa2b5c8bd11820b92079c3d10be102ae5c08bb301e502a605480ab1701158e76e8ef08abb3d141438f468aaf2bc4563451f9f96147a2a9c6070be114be5c082bf01e514b626c85ec8a4f2fd42fa452590c22e0a291c8f104a914865c285ad073113ae2758fd48a3f13ac7e944b5948a12d45c245178c0a17da28ac5f717aa17b2281c6050be114065788abe89fb1e9445387fd0fe913de3d48af1157d13c67bd85491ef913b64ae8c1312b513ae7e7828b1fa113a656b87b1157d130648b8956897f20dc41a82508947266c25144bd96a22e4a255c83310620942253c7a9158d128e4cc8250893b2e0c4308c2d10b1126e51c8a0c8933258c4b28b92892f23d44aa44958a1a2f8c287447b83e211ea249c14b0b52072a246c955170911ee30385f488df14e45f4853a88d326545188a1088cf2e0c4178b5510ad11864ce825088bb2b5c3d48af1157d0e761ce8b8488b70a2c3254457857e0aa222ac33f0672) (ReplayFast.packedGroup 6 0x944484869c92272e0c3a887390f021c441ff49118f0a1d42487c20310f9243644e890b8f4a225a43ac1a3177a069a431c3ff10ea218a484c7b90f6a0942483c177049d241605480a70d0d240e254847684730adc15541bb8e621cac11c81ba92031ebc3d5825091ff1afc34e48fd8996132412748f394ba18a428a48f18256051c39448db8f7623665788aba91af2e0c134809f04b523563838b3f11a7239c42f48d184aa0ffc478872c919f296452d8250919b238439948cb913a1ec444b48c98e2221a4463c525183e1ce2462caa5154e0952130cb8304be2ee413044d389a2134a320c64116fd2306018816f0e3122e618d82ee915f04cc0d248ad8c5a17b4454c209040e093a453c2f905dd05160a28728911f138426f824e910f165409b8885833e2f240d04883839a074412948818f622b5c55e487f8c0a17e243ec2b702da0aaa0c4c12b034100ce01981890e3121e639e870090e70d541ab824e90df2994533825090c7126443783fe90c323d439942fb85f20bec42fca19136d10462a186210a790a3650f828d1146104242ecb7f01ae2ebc069485b8c660524299485984a6195c09e853890af023c06a48559ebe3dc21b9cf551e620dca3decf0d1e3d1eb67728efe8f433b9477c479f9d7e3b523cece931d511a567498eae8d271a54349479b9bf6383a3cccdfb1c291c8e3918de48f2f373c6f247959b9e37aa1b1c3631b7d1e4e6c18d9a852f0a5c6ca46e39b063652345c68b0f5a3c3a345c36f0f423bea1b7c36f0f3e3b9a1b7c35b0f3a3b5a1adc32b0f363b02195c32b0dc63aaa195c68b06560d6c1b78e5e8d171a2c74a432b8f260cac3cc8e248f271e443cb8e108f231e3c3ca8dfc8f1f1c8c3c98de68e471c8c3c88dd08e470d8c3c78dc086c70d1c1b18daa868f0a5c1a38d9685b309d4009838305b10a5e19882971b0900b6007800d04de013c22a802c80ff09d4044820100fd1b9640481db0dc91b86451828d144a2b7c59e8b688d2f2bf4480468f96ce27f225dcb670e450dde5b386e0864f2d9c4be40b5897602d214cc2991a2a0c9c3478d2a86630a6419883771a2d182634b86088b3316643de48538d2e1ef2428cf771f0d213e7bc8f84909b3ddc7c2484b9eb63daa424cf5b1ed1211e794868490833c1c78d48399e0a3c6a41bcf071e3120ce7828f1890633b7477948179d6a3b2a40aceb71d95203e75b8ecc90170dc474f42e39c360b8a3f4ce1d05c51f9e6f98e068fb337c470347d79be638223e6cdc71bb50dae6e48ddc8017002c6db435f801636d214cc35f053233ca1afccef1a090b767ec82dc86833f647ee42d585aa367a194c2d51b39002e16a800b1b410b5e1948d8685ab1f341a0836b06be0b5c16a8d508f9b0ca46c547c78652362216ecfdb05b913ae7e684ea8c133ef430447bd9f76182237acfb90de91ece7db86f48b333e4c2cc46979f221662348cf8d0d2d1a367c5868c8d0b3cdc34243759e6a0dd22aecf330aba1a4479f455d8aba3d2a3d6cef70f433b8c3cfced30f3b3af43cdcea70dc71a2c74843719cca0dc21b3ce6306cd0d9673083648d2739741ad468b86de1b8c3498e5b0d1639aa349c6931cf11b8e7418e8485c738ac17143599c520d62199ce2706651a56711832a86df1e641b786951c421b8c71846958d2a38fa3ccce0d0f2f37e43cacde30f2737343c8cdbd0f1f369c1b1cd93068f0a5c6c043319a520c9a14bc68f052e0d8c1a38d491a4e0cc214bc2971ae91a3e689837799de340215dcc8905750cbe64382ba85bb0ddc16e832f1fcd0b7616e8fee86ef0ddc347832f1fc91a3e16e8fec8b3316647d3868f1f3916662cc8fb08d2f1a5c7d2868f1f351a5e2cc8fae8d1b1a347d1868f1f311a362cc8fac8d0b1a143488f428d0b15747a7437586ea1a447a043758aba3d321b9c3730d223cf21b9c55d1e910dc61b883730d1639ca1b9c6931d010dc67418e8c86cf0d9c1b8868b1ce10dc63498e7e86cf3a0c745436586ca0d9c3458e6e86cf1a4c73e43659d063a221adc35b06ca1a2c73643658d2639ea1adce831d0d0b8e171835b0dc638e21adc6951c8d0d661ba83590dc638da1acc6951c890cce1b983330dc638d2199c6951c850cae1b8832b0dc638ca195c6951c810ca6194836705ae35341ad4329852e35e2193c32706ca0d641998d4a864f0a5c6bb42bb86561a14346832905760c9c34b4783807e2dfa25cca670ef2209c38744b5896a12e45c0463b93ca278431d83d6877f18a41df41838c5a0efa091c2770306051409146cf826e08c233ecf091e1619f43674773800223dc46d477182f60a82248c489092225fc4dd476f84ea021c03f46c18c521b02340c0010d0119b613b84cb025a048a331c275014201fa31bc267026219b433143e187a218142818bdb0bed00ee01d83e08c3f2bac5798af10c3e14f22e5c275014a01fa2a5c5470c6d130613b8181028e048a1f6c4c117090f0e5658ae115810ebe1f683c28513167c144854b075e172a3b6c43317d210d2045c27501460f4c0fa808a85cf1d1c41182e68ed710dc5da84308ed3282c60c8a108ebb0a845e582a48eb70324071850c82d309ec2a38141039a04cc0b447598bea2fe42f847578bee2f6c2f840ab815603da276c4ed17091d4642f8b828e77216c5c1473990ba2e0a39bc85917051cd600388d28e67))) (q (ReplayFast.packedGroup 6 0x1cca12fca651199096e5c1825f1766096a5ddc12b04552ede0978508805300a407c4bb58072094a5d8c745170127963a289e516fd05de09e81770e510196172806501e12eb63a48460974f2e7c01580c504a52e965c080f50156026c0248656974324dc0da8ba09747239c5678937127a2e8611e8254973f2e0407e809d01e91676068806b01a515ee2bd859c83b7368c6d281db03c6094a5cec4b301c3029c21640af834202bc0d140db81c2036c3b64b9b845602c41174b99829a1e3429b4b978202040c5c84b95827a1ca25c7c0e704a52c5e45b890c935b151417f850691ff04dc01a821f82f2068210dc21f04361422198c29906622ac468747af8e821ebc36a88fe8de328e43a28a0888b3288425a845914210d8e7c086910f650aee13d8254852f2c246c88b7f057633fc14b85bd15da0d8a304c6f10c11211e4d6884686e72c5c4d683728d1b1bc4346455d935a15723e3cb090f8d1a4e4d3869286cb269c1b2479196122c143c88e1486cf269c1b3480b934e202a194cb0906510b5e58482d685ab2c2416a436f960a269c584836f1df10cae58489a7160a0caa391cb09160a1c8a3c7cb09160a1e3a1adcb051612269c1ad8ed4971b2c14584829697172c1458487911c1d2e265848b0506c50d1e5848b05068d0cc65848b0506610a665848b0505311f3600587cc86d7002c1b548538de2214a2ccc6f10b311a46378869090972c5c4254849962e21221bac9ad06e91a164d68f2b0d092e1e58b8f5696fb2c5c7ac4b7b96fe03fc01b80d696f305243944b778572106a2b3c56715b22afa5bac73f133e28225b9c31b0859016e0d0805b03492dc62b38ad9157d2dbe0c5818d049d1ade3e086b696db16ec7014b6b896a28e451a8b8516d30c7c2164b67809e093a5b2c17b03412d8e45b87bb112d273647b89cc96c326e461789ba910f00f4443444f9bea0a0c6fb4447888e113c5c84b5982ea0a825a7cb8316aa1e343a84b4d85720a925a2c3a5074e2e425a1ca3114252d0650c8a0a84670234134823296672dfc01e84890c81298e30a8a6296573a945c28ec71d922c861d58ead1d1e3a5a58fc60703ee08c258ec737184e1b2a58dc6690eb92c6625a8a3907290d7e5678ac480172c241af800b14963642005c32900152c5e7a884e31ea52c266a281391a8d1bc63788b8515e23e82582c2bb16fd2c0e39f87170e01018e032806301a92c060bc8aa895ff05ec57ec5a70af12bde5c28a39153d2bd63a186d311fd2bce5bf803101a12bb637d8d7e95bf0c7c2d38532936b04dc0d049678f0220243fa44058e1627e44da43fb880a0fec068402f808a00bc38c45178c52145a2dbc5b70b522afa457c1cd115d255e5c2896712ad2b0610c83fe957302a438e8430956f2d545348b22956b094434d869d8e861b4c34e443d862a10f43b54ab19a4a04146914aad837e065c1284aab8e7e1d0c128441d84a216fc3c5841c936728644d9495392a62e0a554c04f15412a9e52e8b22954b2bc43984aa180621c6254fcb8515e21b6434d81ba953b16a42bc4a23959e288a54dcad7094d1df65c28af10db21cc23bac2510d361df43ba4a9586320bba546c0350e31026604c80808ec718742fd85f88ec31d8c3b08b92950702e4129499b933624da1d8c3b104a52a0631585f8812f025c0404a778af62e42533c7fb04a9237646e873294c702444ff4a5b8282151c2374a539bea21dc6fb4a518c2219ea197c9710bb10a6667f829885770cbc01f82ba949f3a5c7564a4d81aa01640684a4b9b4607546d24a499e12114c7854a4784a6220c522c03710e925ce4b98b848eeb0b4c3ba4a438a6e2f9c29d4a419ec23dba51ecb81014e03c243dc87b04a928be0468656944b2c2c55e4a2395b2276a0d7c6a90f1a06ba503cda310223692501cdcb1ba508865c187810fea0884292432d865a2e0a500cb830f021d4411087f493ff04dc11549fd8c0e17e24f2c0ff170127764ee852493c729cc4e649e19bea21ec6fb463f9e1218fc78549dd83d207244dd4205842208144dd49db826e143a10ec739043a1b2a4e7cad715791fbe5c187810a4a08843f7420f937e083c4db432d8f020cb24e6c8df0e65272e15882c312e1188631085430a6d26ce47481b486970d441a5824e840307fc100824e83eb07cc0fa824e93632e143958c33072526be6d188091b4926b67968a271e5d269e72b88e91cb125c62a18970934b0f2406949a3807e034a0d7c1af0fe925e643289789343239449b823d137d266e607893493331b645c049119706219c488499191ce1a62386c70704a1045638680d0821f3494691810f022a094a4c2c70f04a125f64be8b808eeb09443ba870e92fb0afc078497990d62e4a460cf011e290206040871e80a3014446048ef970a0ffc12a88ef0e5925de57586a892eb1c745c0497391f62ba439649718a822e424b7c8f511c2297c399495d90d209524adc2b91701256656b87a915d62afa3d1c7a30f4e09424aacdd31bd11b0e361895492af2e143688af10725255656b8931185e24ca2d0c5410b4214ea4a9c8690e2a1ce235ec6bd0d3925265c1878110ce1d4249ecacf11ce06d649781b5126d15be1ec83d70e1615ba496c3d704aa23944de492b8b060b122cec59d0af124a63e082a08de72e0c319814b0de524964648b82923b096c5e1825c9237) (q (ReplayFast.packedGroup 6 0x19e45788c2315b21adc09b81a099b302345fa80870cae186447e850e99af093c0968cd685770aec1294cd791fa195c24a4cd582b229d4618430d861a0bba669ca6915d22b12396c433086212d4190872c99a301f403d81a4999f0c7c36080850a6506ee5c28a390375333601b81e30345332e0fb82a08c03180433d4cc9877a17c2663cb83117a1e343888b1c986f2e040538c36998b2dfc01b885c99871e1c25c4c3195e230c25f4c99517d101a621b806908591a0e759868298d329846344cc183fa0fac051876e997f04d42a3850e997b1ba477a4a039c061b7c3758a0299772e0402980f89973292431f80030cad32de303862907c607dc2fc4cb595b229ec27185089967288423f8989141508865c18221182e2802658cb83116220ac12887870a4932be2dd8dfe925b180c33d48a19432284228ec51d1ed90ab675c8ebb055a0ec20b1c16302ce24b244dc89b11422e4a183c749060d32b64128b1680d701ac3574cab97060ae412e808304ad32a6042853c850f1ad41434ca78b4e14fa63fc6d318fd329615c82569947026c48e4ca194321da264fcac915ca2b1a414c82710520942329ceb90ca63aea3fdc77b10ce1fec3934c9d970a16cc029839499372dfc07e86ae9817123c6054c998f161c3a64bc7470d452ade40f8ab6992b2cb45534c938e8631f2214c5b308512df65c18b4910d61cea16acb7d05aa2f446cc42d585aa36c25e8cda31b4a2f446c847679da2263476747658eca1d9c12a4215838608541284c91943224da5efc47d17bd11e623b848108f22e42187c30f05dd10a63158428955329545758acf158d1d060bf8aa88e7b1cf43a0825083a72e1402984ad0729073e0e981cf1721308e5628c231575323e335818705551a7e34f85b3063e2ffc29a4c8d9afe1e4c6d68daf14963644371458f8b1e0a8a645ca1d13752d6e5ad800899132d5440f8b2f154d321e0fa82a0990b237c1688732847307ac11c4c838aba3c4478986e91dea1e8236dcaf1094d015636d805517013206048822a98ff22f43544c7d932a28d45044c7b9bea09fc6fb4bdd896a28d420b876c9523181c62547e78c52138c34f47d78fce1f5c6fa8df71bda37845ee8dde951f31843028756919328644c48a12909707dc155484784062d323c2c73d0e820b4a260c12f098112365c28b831192102c1ff88630f0a1d445488a8f09191a16423884a86cb1a14425433386660d92194c3291b612df616a8db290972df4425437196fa3d9a1b3c367134e0dc47504c6f86ce3a7257dc3671d3516d62da8afb170923464688b8498cb19d46374a95802a2a52629c15b18a530ce0ab8151186530be27784f3185d2f5e5758a69153523ce27188f295eb26245eb4929930631920bbc12502ed1e9e3d38af4921f2bac5788b85063e16d429948f18f7624a2453c669121d21e6411870710f10d260b588f080670d2401944c989920c6c45342d9801a0b6220ec15d08392eae0268baa84bf267412f44d189a20f3c17c86808f271f1c3c9485790ae2dfa63ccb81013603d262fc81d18bd0eb61d68b8298ef0af415c8b1d963a2e0a63ac8e7159e24ba639c4db09ba093a1bacf2506e931c636c87ec98df094434d8787103631a254ac88f152931b62c685410a2131ae3c38c6898cf260c6334c698ef21c3a1d6c2b907591c2659e870898cf0b4c632cb31103e2fa2631c41d04a1318626a84d7049d317e383870098ab12b423b441d82b2055440d841c97532e0407a8ba901ed313e33a86789093211c42445e3826e178a5d5c16f15412e266278c5517212e1e1a38b890b7a292c6c8491d970203d45d585708d5f2dfc04686ae8dcf3c442aecb871e421572297ca190dcd08be5c080530a5d01be48e8b8280d701ac037822e94cf1ffc533482d9166225a415c82d1056094262ec021003e043c5bf45e38bc617440364c5b9472282262cc98d1432282a62bcb390e11315675c83b91d75314e33a8c5191c61cca627cebb1d720ed4626c6dd17092fc675c8bf11d750ee64b483b917091ef63de8372989717bc5fb85f48e572e1451c86d90e5531263a487470b7d311e5c08a390d0d31063e18a6d1575306e39c8c1b0e7530f62a38143148530e63db8aeb14da2b0a61bcb81057203d261ac17502f2093a619caeb18631a6c55d410d92e204340898656985f195c036c22b00da08c2616cb831bbe1bac6f48dfe86632dfc67f833086c73dcc1b146838d062caa614c0651105309e16987328c87099c3214c218c1617e260fc7fb0f021fd260ecae515de1ad23acc62b03e21d6260cc993132e0942380c9970e361c0219ac10102060cd41e44c138e8a304253bc57f14ed1b7e70286df1bbe37a2322c3d10c5a1912608c995146a2822607c9891681303626d88b894a712d451c802a83c3294c4f0825483bb07740f08b908e3f028c38f4c0b890e2e42604cb7d1ec9301e18f876a95b7227c56d87088c9702443254bfd8292290a29dc5a90a752fee3a4874704a12fd6048809310bd2fb64178be996ae2c8a5f2c3210ed52f8e2198be50861171e0d2805b0b8d1486029852097bf288450549f793ee0a2a5ecc0490155024e0498b7e97af20945988b2297ab20bc5aa8b229797000c2268252978b012407b4bc3828e14ca5dfc03901a5168e50c85a2976704bc1154a658e52146c28748f991f2) (ReplayFast.packedGroup 6 0x21a44ee479f8f3a1e7a68cc8df11f127c64f8828a9a2f279c5b0499d933a2e0a476c8ed11b9240e1f1847f12051be63c3870e85d70bac12a86cd0df1345645888969a272e5c07c4d059b2234120fcc1f9105e0a82634c7b70f0e31a235cc2bf0d7134165c68d0490c3238c4304d0d90922132685ca4904a63426784844d1e15341e5678ac69a0b16f4576868a99db083c1ff4bcb9e123c2c5248bcb0c7d329647188f70e65204647189b690132024408825484ff37d413f8df68e5304ac3944c1f87c614525e1c967183e06925c3c7c90d91275678484491e151ef651489d512f21cea1b9c7bd06e6110c7704b09877a1a023d9c7b30a3d2c162fd85ff1721269e30c8b3f0a111d9e30c8b2d0a111a2e5e18ced170d0dce3b38ced1786387c1b989a7160a2c243458f1e852f33b45e182968f3f1d9c3cf479199da2f0c3c848318ece20c22b1c7670ac50dbe3b38ced1786387c1b7472399da2f0c391478f99da2f0c3c74b8d99da2e325c5cced17862e2a14ccced053116f65e185bc8f9b2f0c3e6400b9786002c6e38ddc89d73294275451f994a147a681c7671db134065e18dc499fb2f0c6e14cfb8ece3b6a2abc7bb159e29742ab4cf9826e181c2894a8d87fe26c24aec055151900d6433895c805b00d40164a3f825a1ca23bec1370c0e14221adca3f0ef90cae5e1876719da0cac3cf8bf106b533de100887c99eb16ec6ef4cf38a2a07ec1de4007800e2e42678ce011b961e5a44dca2d113533be53486f68d931b6457887f08d7b1b2435e47998f320cca674c03d19d133ae56c8abc99d304b4673c595034133965678a5d1579338e07380bb04a53386459881911953376258854e99b728646078769131a17b20ddc1d7037533664738782824b04f4092872899ab138c2df853297e33a8c5f88ea4994b3f1c31a8fc886d72f0c6e2836a990f37bc36f45218a422e1213fc28304fe094a613c1f715212f960968144978736e40fc8dba96db2e0c6f08ded16d9241648285ec978314445e0850c80bb017412949158c5a24525dccc091ee52ebe3168502920f1eec37b417f82fe241a3cdc79b08c901fe05283d300fd172e12783bd0b952a3e21a8bb9086d107e20b83d1083d27ee303823093df0ae40bd8667055508ce09b82329277133c303893a868f33b45c08d1115620d1a091c12f02450cc6676833093b718b41e88a8e934b28644cfc2d10ed126760538ca493272bec758495f93261cca49dc58313b524d616c824e924302942164915899e19941f189fc920b30042f948ab9042208c12847db899e2a423c1ca19137d08e60c382388e9b19a4150474b911e0c7c5e146a783ee1a9a10fc031043d0aee22689f30575010601b8041033d1ade01f803d126912ee5bf80ff1989038631980e089570c7c3198b9c8883110404e876c88e7029c1814205866637fc70940eb95e22aec3df80eb08e62e0c2558c31133e236c3e084bb0382308c5bf86290e7e2e040df82750cf22b6420c82bd0bd622ac5918b51168e1adc46d8af115761f040758c31097617ac4cf86290e7e2e0433c8ad908b2241426382050a961d2a102c0eb11b62bc455d87c10f7e11cc61884bb0382308c5bf84c7133e11645108b83095619e439f8b810c5222ac5918b4716a217ac20c82bd037e2b6464589b715a62b2448a82050e991ade35b80370062223c5698acf1592248449d84b5095212cc50883ed142e1f6c3c1493b97e6217c5b08a19122a0812490c13717fd1e0e4bc85248e9b04dc3a6420584762e0c1968921006e1e0c102886512f209542e489ef0da22f944af47838a4a1f6c3c18321063e0e4a490c13703411e0e0348782920b2b3c33c48ab95b22cc409b874d80b62ffa3a5cb7f175e2dec3f445eb8bd6179415046b781a6269406e80e5018912ee5788abb0f82236c60784ba8d1f0f3c12744bd87a21fa225dc1f70cd20a82239c0eb1862267c5788abb0f82236c33c8cd509762e045558469133e2e0451c8a130db22bc420d858f057a11cc23689050c5a10b4190891712bd12ee46d82b915e22aec3e0841a88d32aac62d4303924210b2075ca73133a19e446d86b719b62e04075846906060ae420d430381d626746438a730cf2236c5788c2319b603ac0ad86b7159e2b245698ad9133a055c51b8a2b11be309c19088eb1276303c50c830319b22e0c5c0881f0c5225e45988cdf0e962c8c4df820f0126131c3a68b47097a2dec25d868f11561c844fd849d08a61e0a66cc13700b62ffa643ca1914212fce2a587e892432fcc217446991ea11a4490873297ff07dc263860700da195c51147838cae2e62181c13705460684181878312691fa620b843d086602741294693825a1422075ca730cf2236c5788abb0d6e308c66d80ea8c2b052433643339c3e0cca232ce1f0d250d6670f835888bf387c3f442e39c3e0b8a195ce1f06550d6e70f835a8547185409b850717fe1422112c605098e1442075cb7f17022674000822508c6119447882a303ea278c0188719064223d4075845e844b2b3c56c8a7302ae057411288f5190908960ab815d190a26740008321044a18a45bf813700b606840188c8719b207d466e80d501ba0aa24d2cb7f015e269266fcb31136d117e22c845f085a18a266ec46d08e610b266dc99d19422dfc53988db0d6e000466d803103ea0a843344cdb94e6)))) (q (q (ReplayFast.packedGroup 6 0x117c40544eb85c6202a1a0c4eb068120c667d883099fb33ec7774ce399f63bb2194c3291a010b5616a8d0086b338641ac4ca59b5e33f24eec9dd1705172e10085ca8e5b2f8c396477590521dd24bbc7c512ed296652c8ca490c3260443049ef840627ba1adc35b170924560f889149747131c5d14cad8e8a32b2629c15718a52a560088a9498d313140b88583153920764c5881c840f135c10344818c9e120240dc81b18d105de26e817693c7263c4f144c9879e1322192c32106490c8e02a8322842b01c4671419d833a0852016c179005936c601b80ff03a2011c03a49778dae22c44bb4b4394322d0a695cb81172e34ac5c84bd9970203fc5ec4da98142093a6a8cd251a463544087430b8c0e17ba177c30b05dd2e2e1e482e482df05bc0b5824e88cb2e2c23245598ab23dea1f8c3f11b5136b64588dab9032225a6d4c3db18c2081a3c8cdff0f310cce3c883329b4f18642884da18c0e31842f74973946225ca6cfca35142536763c484b89a3b1a6c20c871b18ed058e68e816293ff181c4ff4387870a0e1c07847bd8f7a2e0a6cdc5bd0f291ab661a86ac9b2f0ae410182a49b2b28645084d938da61fb258ec9e916c1275625d84168d071a0c61f467d952e2a4c58e400793aa001c33e44ef89de13e40d24d039d8a340a341cacf0f8a1a0a6c7cb7f007a034a6c6c3c91751362e0bc818299d305d46744d158f7634526c4c16d0bd2291a6c3c31504a534f618f8d3c9b0b29741af4d8389663552288c511177a142a50aca15145628426c0c4e3120d35f638589f916c135ee30c8605136d12062c985ff090135e615f82aa8903120433d4be582d62f926bbc5bf15752496492891104a935ae13d82ac9aa300143b24d27995e2e02689cd271701081e0b5820699cf0b1c0784cb7840619a44824caf814e0b1c0784c8d995e2e0a600c3711ee514362868c010a0d307e19083028c3b18742f84ba38cd232da074c0e90b6a2dc2074c7bb01d1046669281191a450d8e15c841a81d303a42da8b710f822e8c334836297471f045c18a191ad92dc661f8abf15b235aa309cbfb181d183e09b85930c2614222a1c60f0a86142a517cc2d0b7637fa479cd13170103a607485b5026e181c3dd8d5090832b3c2e887470e921a0e33a8ac48ba3286450540e98b6a03a42e887c102f205d434187c10b6a2dc46b54729898e309a341cacf077a23cc56145d181d20a840fb4449889211445c8451980fa290a21bc03d19cd0dae3148c1e86c707dc150428582220432095cb7f0a8e0cd45174041808203e2076c2b1055103a62638a19023e16d433481f70ca21da45058a11170212d46ba80ed0b6a131c6ba8a190cd21da45c08a0b142212d40fb826f02f20aa415880e907a204ac2638a190cd2282c50884b50ed22e0413781f702f20aa415880e907a216d46ba8ad9050a14647ae42859c1635fc16b82d506d6340450c86690ed2344414c8c8d19fa37643eb82e302f235b46ef8ded1406385c1ac8367023e16d42638d751416284425a8b8104de07dc15482b101d210dc7478afb0ca217441e88ee115b22dfc5588cff0d1630b470983331d2e3acc407868319f620c47768ef51e0221040188f1d1f122124278813710ea1464285851d0a8e0d8a095cd6b159e1462076c6b90f8206745598d6d05520af415880e907a20ef42e8812b0e5203b40a6851b0a16239c62781c1037e070c46a8b7f0c9214941188b0304220a1443b8b91172e2e8c24380d28d732afc61f86b88a33313c53e81bf11a510de2ca88fe81d316d46ba86510c52047c6bb85d314ba2dfc09b850b0a3225c4086843701d228ba6bbc6070ead35d61af86b91589114e70b83588577114c15d4cf9898e195c67c49fb826e27ea5b9c629049e0ef45b94d7394ba03aa1b1c1dd109a0d8a6b8cdad19f930fe55f8c3f157535be0ba86149adb1da45c082b9083135ae263877c9aab0fac6aa4d69813a114c2174d678bca10b2079c60b01e535963728da492430fac4904d638b2a33e240ec707103935867618d029abf2e0452383c91a5d357650c8bfb1415356e0fd81fd049d3566033807117c511b625a846d1421147e50c876886c73bd41e885e51dc23ed477688531e0213ac78a834106ea0b7460483630a3d2c0e01f803d125d207640e8b0283bb3c247858d0b08a211240ee4d5787460cda6aac0a308592f4e5e982588ab315647be4d538b7a37526a8cabb196b32d455f4d4f8b7a1e5a6a6cc2d1bfe16f422781da8deb3c247858a4905751a3634686f50a3d0aee4fc82ba820f3b0c6818ee881db03b408381a499e3368c6d281db04f22022616cdd51bbe30b46f48cf09a973dbc7748f611dfa1b9a33fc43708660c4433f4d499c260cca6a3c5bd1baa37a25c7c43700d22e3a6a2c0a71955350e05386fc8aa7138c53485529a830c5c1774d3f94aa0d7a69ec06906f534ee30381370b2a31842844d398b2a1df235ccad90ef9156e0fb86b88ab315642ad82529a6f2954574835e9a6b31845484a2f81a62dfc01b8a2f01a934ce5fd83049a631d1451c8a129a5f02745d44033809a00ca696ca6b139934ae15a82e4840f081c5f24b099612093a694cb31156d349e05380f09a43015407c4bb794622842496c48f12592cf63038bb6942728645094b37967a2cdc5c94d1f87563a3a68ecc150add346e2fe85f493bb) (q (ReplayFast.packedGroup 6 0x233a089c11300e933763148ade925b07c431685f08493133c12446278c4e3372124c1f70492199c54842c58b120b122c2c585125933263168cc8849309245c08ca38cce36e23a5c6290e95226e5c080fd1945130606080c9072d0bd60a085471485099e13382f488ef2e042598d12849309243a289890ba10bd609a823084930f8c2678915170628641a78665131223a42d68ad704921ec456b8a19069e19944c488e91ad62e042568c5500a60db449b82e9128a130453a8ac68493129423b836d126e092452d86c1063e18a45c7804b07760e820e9c053095a074c4b483a084932b5c3d88a6917aa2b1c592824915ce36ec3d8882f0e8a22cc509889b05e936ee5c08db9830e0afc425451d94ba2fb2260c9830a3a055c47a8a73098136de53789cc98f32e0407e8c78846f08dc5624db59bfe0d626bbc6a31aed36ce0b482528c3b138c55d45fd8bfa18726d7c4b514192e9657d8ba49b3f262c3518abe9b27225455d4d8780da094a6c2c03d08fe034a6bcc86d0152231e4638b829aeb22943a84d0d8e3a1ce21a3cb7f19fe0d1a685c01b0032007452343739d8e20c21b7c36f06e532d626386290be12dc623287230dd61e6a5b2c8e70ef92d7665a8aba94f7239c497493991ce24e24e8ca7b125d240e5c28ea30dba1e7a227c9e1089e047a228c3451205001e7858451000d254e15682790ca516ae2c1813716c914562d585b50a2a199c4c3898b0d362dc228ac5ab098e18a44c4898d0a2922fe4e8895286b723d41ad400994662d7445f80088b5716d42d58d0b021116ae68685ab15b21eec55f4d6d958a2afc3df82d29a1716d468685ab15b22afc3e08cca988f07d415049999332311a0eecd0b03ba00dc0cf476d83c2000c13f434181461db216ec34105b916ae2d584c70ef935ae3a28d9e9acb027407b4d4d8c5a0ef42fc4d4b8d5630b268dc40317a9345e1aa86ab191d34362d584cf0b061df2680cb83116220644034a459ac2352c7bf46639a16077452242098412024c3314cfb8e16345a679c20f174226fa2dcc7450b7106ee5c28b81116e28e40dd4cc3916e364a645cc6f1d61300e6b5865296570824331480797061e0443388068e3f0ef438f48ef970a0ffc47786d1136126164848984908328ec5ad45ab8212210460185a7170a1a9c64585aa8c07180c5954c17982e1492645c55706d516ae08488410d4e16ac56787bb0ba22b1c3a487470ce9233e46788cd04a124f6596893c990b1e340d787f5100a0952625c619165a312a36bc90904a21b5c45886a89907206401a8844980b2cb45ea49218c5a2482513c62919e60efa430c0d5144e2c0a403c525182e25223b2cd250eca348a402c805100e2e4a2f7cc050bdd1b1652f8860842f085c3624c2d82da35e260ac2990dc52e967588b339d8e338a2b4c3e30ad1210642085b50f7630fa420c1090b6a21041b387c1187d21064208c3f0f82332a595c5fd172d2c2630d8d1a8ad318a42f6455b82da156a084c56902112ace6608b0894af1eb46414a2f81ce0c442174a0f8e8e2fec4848cc293a7361c3b5493d94ae2f523f7ca3111411d6602480748e0f372c6e98795145d1b7e5cb80d48d733c0c78a4617808e195a28ecbfb1685077e6d181df1b49140e26386070eb1042608485b50f762dc2232cdcb0f1e1e6c67a8464883728643c183fb982a26f214bca350e8a283a0cec4c71a710426074866902122e145188a191421047e6b28da2821319a42da8a190ed2131c5c0841b0b6619a450c8769166603a450884b5170216d4263859f0ca2047c0ce8b7f02120ae46b687c1157e2b6431885030a22089428686190bf60a5c0c98d6c852f2e5c06b80d301262724645410996663a3c7058d7f05ae0b542d98d911b3219a450c87691a220a643718ca51bb22e045bf8ab1052e37546f786df08a62bec00587d709d603a45088a311d4a3ac4407811f0b6a19442cf84c7021206746168d491d2e2cac756883107f5106e5c182b90835140e5c0833517490fee5bf866914321da45c085b5098e3c743288bdb0dd23e2408f86b9026e181c3df87c10a86142c20c8b970a3a0af41588b891ac2140c5988b5718ce207c4a989490e0e1c6c30b87390cae21b410ec08d0469067650c876917020d7c61f89d3057a0ae40ce41099afe0b5c16a800b0b6636446cc866914321da468882990dc632946ec87d71c162ccc74784eb01d228445188ea5096a2e042da84c70b3e3c743288bdb0dd23e2408f8dcb0d7235d46e987c11bde1b7c20c8d6d08a60af41588b831bbe2bec6f48eb1101e06743be81370c0e150c115850b17222e2404985450a3a30bc7638d4d0006012408488311a9203dc74b80a91d5a35842818b57162a2c2c10e84bb07b106765c18ab30f7e28645088a310ed22e042e8893d1b0a239c52f8675125e067438d81bf16fe2c0c18e86c706ee0c8c3f783d70c92182c42e83fb172e186c3ab4b3381d216d43348a191422131c2e886b91a7235d43df8675037e2ccc4e4864893a730fc3e0841888371ae43e0841a8a0713c47ae8cfd0a0620dc686480b986a1062404cb57154d1ef66d188091b49140e2788fb510a60d0416e87b30d223e047b98c0906ea3c547818ee90c52140c770474d93a628cc3de474b8026003c3a544c182ba32121b3c1f70e9907ce26581f309810b8e171836688bf) (ReplayFast.packedGroup 6 0x1b4c48d487180aa1b644ad80f086530ca46d182d505ae35fc5e78da4863b2dfc01f831c82ab0554584425b86ae345a05dcb830286096c05d8a42846f08dc6cf483593123012404c995101109361268870858320d41604b4392fe2d0a45dcd8516fd0b1619e82c48c03122c30048419176210260dc9811a31149e29385ec982f306c5c143df87be34ba04cc3eb041a0262272cb83182e1d421a8c3e909c9096615e825880a30d44028498f931e36da3a0c3530e81379600e801903b5378e011801f03b53776319842e837b05340de87f2923f247c7474189807a0622628c7c50d461f0c1688c509a87350c5c04ddb8c6617a26e8c2cd0892106a541c50f150606926e7c27b0a9618bc12a8619041d373656b87a9157d0e7e52e8ca880af0e7c02b839496732e1469e831f073d2cd659a8b3917252f1e47485108a7314f45e385389257133c4954dc986021442541c05b15050a160478657178104361a78b8482170434142810b0cad2a3626289710929215e07e885684971314335834f04950c3e5c28af115190bc6178830e9b8f0be42854d6b92fe35aa6dec3c904e22e5a6d5c74514720a4a5e4cae918922aea3afc137136a2f240cf46818d022afa343c687020a1d7a6b2c4b5094a2822697c089165532de1f18cb6939f2e1425282e88c6f0c4c214442d8f62273a0f5c1eb0c6d060600b8011077a18b4216414583d60604097814499eb12d42548a0c99532b3c33c4533995214ca2d2c59b0b4a2e5a640c60b03ee32025fec1f70c162e6a548c62b17f91fbe52a8a9089432e0408184a101e91eae1e483350fdd0b063d582c095372bac5348a9a9907320c129407b9706190c129823100f6096a059c25305fe02ca673cb7f007203fc06946db85a62b5c36d46a182720bdc35044979462125a2aecf130ab9334e5c0824f009a03e2647c09117762e72644ccc11739310e0a582c704c502be5bf80af1885315e02a87308ee71d243a3877298870f2442e477388060944230877297df023c06a4b9d8e0636f204ac4611911020604a808090df2cbc4378b22969b2e0407e8d64881b22d42064b098f12261256ec62d17392b0e1e88629111e04943f44ab397d60e5a2bfc48b0afd25ae55f868198862af21dac629111e1d5a170c3b512d60b82272c4e50d012a465758ac294b328645064a039ba62db46f78a0294a305343c6825692db2e1451888fb0e610f3e1e7831b0ed5240e56c8ad703492406252831f00d1038618d80e091fb2b4455e4779812602245b041c9839207a45b04007800e3c22386c7790e1923565c080fd1a5d233e5c080a119cd1d8e0438762915b2e046888ab1171907be26981ee90e321c443147999d1e240a3c7cb85072e2fbc1ce4755931a262431485f68e67262c46a448389062dfa12cc0a90eaa03c2042c0bb010a0962383c875015e01722dec8fd0bb115fe2c98a508af72b642c18cd28ac307ac5a6446599fe2dfc5c08d1115621192289ca1b18ad0cce19887c71b3235c437185bd0e0e372c3c7833319ea1e62157c58915fd092e2c18afe84932dbc382411b899e0abc19e811b069e28642b0876914161b841248b090a26237c4cd824518562e0c40c8b8100a612d44be80a90f1a22c446386cb04960ed22bacb311a351586157834d06a626344c48561055e262c4c38901023622742898dab19462e022b0cb830cce22b2289c7450ac21d145c0805317f625f413b85128ac312cc5c043b592f225b41704249855e0d3c50c83b516fe1da45c083530492371a1dac11b113a0abc2d6897f130e262c48086ff0e9618a418f8b830e06360c5c082cb8e8a36aa08dc4cf055e0d341a9834f0236303c297898d0aea0c2a091cadd14f5046e26282af069e1d145c0805316fe1d243a3833d14320d341a982490b5a046c4c48b09096a15842018123170624f43038d5b1566199c13b812f167a2fec46f850b0afe1dcc399899b0af60c841cb83b50596189a32cc0c7072d1586157874517022dfc1a982491b8d144e051870282370abc1a787451702014c5bf8749067a28641a68353049216b46ad8c8f161212d46e4860715222acc2b086590c9a09dc0978b3d17f6233c46f851304622964190899b02360ed41cb4dc9855e09241a9874517022dfc6e3c5ad0e962aca2f8c62b0be1323e16882771565320e32b87ef862614f23bdc1350a8e142a3b1c13704550eee4c689891259030e5c082e501860f221d8c3bb07610abe5bf82af19462e02290c97f0fdd030e06185208af713cc08d823088f31dec64142af8cce0aba160ca710e1d0abe26782af184e262465042af87c607dc33284cf030e323c2bd82af058212943b184788187030c1ca4dc39b8603c26d5c8b31b5533863a28ce0927b262449e4dc58ac620ca2c2c64d0b09370e25a84ad05253706165854e87470c4c1d183a09b7f05c444181ca9b7b1d0412743fb92fe0fea62fc8a50d692c2650c8a108617356c18541239702014c163812301e20284381412383da048a0f7c24f03de048a29dc14b0a751c4e6ac82528adf1d1c62f43fb946a1d1450442818ade0f5c1fd427d850209f412945558aaa1c4a1dcc4d916110d260fd8348876b2e0402983b9076a34aa667c629199d36ee3a48bfb05a21cca615cb8100a60b1c23b476f8e6e1cec6158b8283fb07f43b74db9811a035a467c7490e8e))) (q (ReplayFast.packedGroup 6 0x25c62e8898b130e25c24b1cb83013e019c12e48f78f762bac56343bf802e004426f83be90c71eec55448158626151429c434989c20d22407c80f102a2fc475844bd8c5212f2398cb85147223dc39841818966029c18b81808dc70cc437145c3937a23a44d3424d92ca258c12685c310c5334602984ad01e133161e48335062a1762646c0fd013a03ea614cc8d1a9106ce0d98c28993b36646b84c8f85a222824dfcd45170526e605487170e362e042598302921716fc4494129899604a2387c8b1121519864df8a1d137112e613b84b90e1e093c09c86608fcf2af434087e698e326341f1876898d70084011801d0c0a36da325c0930c9531865348906987716d429c4111859a105c0888cc49843373c1e44c0d92fe26fa3a5c5b30e952ff65788abe976718a426383e090c30cf44304bad95e230fa5cacded1c05015e02b8b8e96f318a41e88756954319d447e47fb8c1607dc1e88cb480e31e043fd406780ce01c4219439d970a0e741cb85b515412c6e6d18da5101a204c5c94afd95e231c2130c8a5112d02c60588cd104c12b0e5c1862d133912c62588b9095430cf461f4a8d8c5230820e5c04b03a2072a058c0b1016e0692507cb85063232724f3c82b1a29157e271855f19d5238635188e092e31a8c4b849df941a30ec5054971959e1a024afc13700b523865748aba886f04dc21b48938f762bac55d41bb970a1b640dd487f819e288a110cad7044121be30283f490c3160457e412982522e52177c2f305dd0c36179830c905b03a429e47ff80da2a0a3d1c607176515360978b78866b0cd42a68551172d1c1e05480a7170222dc3a289988df31e8c37c46cd9556283235fcb7f0032007401b87071989189e2a58df30aff00845e74565825e005c6ad860700d914b62f482528a4f1adc49b8ad91109145e2d384d90d811376630824f077a136e17b8d4087eb18a41fa44c98cce1a9a24bc2d11ab910f6314852c876b1d440f386ca87072e043a28a3903ad0c0626389710a1d048e35f812285b31b343ff83cc850b29ac60d405d8172017212fc71513ce277a112c1f1046108863d8868083eb07dc58d41eb905e20b209fc7a915e22d7209dc13f02761bbc3134177892e2e1206dcb830f0e22c401a84e481ab0ae4689408b946202264bf8d94810b082c51f4081810227bc3a28b8081031d243a380811706022c0428893112a2dfc06d8177112a224c0458b8301022dfc06d866716fe1d145c0817b01022b3c44980850e822fec00088e103ea0aac06a8b7f01120b6406e886110b9035606a8b9c82ef09445c288f511c2257a06dc6f918d604e464040d581b609dc60c84d91706035443786290a4d036e3058c8e81ab18d45ab8526810313643338df902f62fbc2c186051be600845bf857f01aa2bf43a2834d06a62e043558bcf0556121416182b113962a34112812d07ee02045ce40d5810a212c449888d112a2e14578822101a9022e5bf808b13de1d145c0408b81b637e404587410e8e1d2433a84d90cce05ec5f785830c0a2bf46f982d3069a00846f88bcf07060fdc349408b810a212c449888d112a2e140458af10442035206dc7451701035626c86051bf2160c6f98279170a2bc40428a3111dd022e3a387490ce902166fc889504be1d143a3874917022dfc06a83d101160054000801109b60c6c60682510c520f3c20b8409076a02145078bfc810b2e0c15c80a703d6050c0428d9d0a6d022e1e8825f16fe1d145c08df902f6022c20b8177154200c406d885c82ef37e404583d10e8a2e04314843d179e05ec33384d90d562b0c293408b811603545bf874517021d243a388950e8237ec5c2408b8e8a2e04045824f03ea05da06ac25f16fe1d145c08df90b061314264854b0a2e0f4c180828501aa0fe46f9869301fa1374127451784be13242c184c50a961d145c08b7f098a199c3148bad10fe0f2435584dd8062217212fcdf90e8a2e043a4856504be13142a584170cce18a41e88bad10fe145c1e78bcf041a2dfc1e4825310ba11040128459049e09dc230430186020fdc5e740d596fe2bcc06a80fd19ad097e3a48747112a097c3a28b8116fe22543a387490e8237ec5c2425f84be0d346fd8b8484bf1d145c0808b049e05ec3a28b81112a1d1c3a48dfd1bf209dc26e8bfb0c5207d412f81250642105c1e8876a9bfb199c26c862907a217b4105820d0e062e146fdcaf11a0d2ff60488bfc975b18a41e8843c9587022c0fa824f04ee2eb422c8ac29bf327946624d078cea341a6f9c54b1b09011e02380f897570d5c5d54df18d5617ba249c1d1008e03fc01b849300e9212e3a2866702f62e0415f884a9bdf093c2698a3e8cc30be43304deb90060bf26f3ca1914f526e64dc809301a1372631584c718792f4e61a82a0979b29a45748aba96ef2f4c12b45f38ac22f345bb45ef8bde17ca6dbc4c71b09367e5088a21179d10e618f84b30871361612986571b9134be0a6814b0d9534663d487ee9a2f133c3338c2696cb23a45b2442d85a610b2283c6d915f21082073c0cb01ce141a464ca3911913016163805303952fbe2c1854a979f2dfc1e48bef04a52c26316867e953b04cc0e681a4939f05c454e410d821a273a4f0c31f1bb91cde65f8be10ef5084610881e90e6d1d960b3816515621d945c0495b8b7627845c146cf8c0e07dc367491b84a2) (q (ReplayFast.packedGroup 6 0xb06293854d0fae2db4160468b9a2a2dfa25cc827097104460888b7e8cdb3b2467145f99d9233f22f3cec910611756637880e8b0331bc759457595f6203a2b6cafb1d650d6670083588acb38046a443298652375a2a7c3291bb1002e194800a85ab0b546eb454d85aa3762293c2d50015141e345879489bb1a2c6ea433186621e4a14cc3310f8d080614c879283cf20a40f341b7951e36720d7c015035d06ce61a8200827706dc0d94121824204ea26dc45509b9036e41080da89af1cf448d415582ba055225fca6b11f112664c48d2888b72e0c05383ac88a333445c041ed83da1532210c33909b510361e8886e880729a45ea43b590ae2dfa0bfcb3b15b5021626b808481ab03545c0416b82d605fa18bc0110931003e0078564837706ec5c0431194320b442dc41eb8f0a07aa174c4a9195d0b265c28af10e550ace3eb82b28583114c17142b398be0b8a135c7a904d32b5c55e4267896602aa132c7bb1759093614c87c6847f13644e7423382961a7a112cb831bbe1bac5ca41fb913a2064387803283df208c48540d9879203620f3c2d30df1064e3da8192835f223c45c4193916e141a0bfc1470cd903de3798b8081cf064c06b40e3970212b406440df8122182c0fd8bba81932e0402988ce80f700540068d5b0ec5017e1f283e7142100ce0198745170100ce01988d680872a741e440338cce010c02f807b16fe262406f807b0cce010c6608989006624f43a387491a36139c30c82c50b02221c5c280c904ee1e2c16086a1049d037e06f845111a220bc3c688b1076a24f42c084cf0e921d1c68d8b2516521864201840d15f2038c5fd88ed142a1eec64240df91622e14259833d0f762bac06f86a881c720bc458815d02aa1ed409c81e70a92143a064cbfb0ee600044748b3d049d01ee50c8a9b0e8e032403d80e300be010c4c7882f11a21d244c48d1b081a2fec5bf8b29164a1e2c09b858319d6093429340e382e2010c5c284b300a616b43a2893d0e8e1d244c48d1b062e24ec5bf86191912133c2c18a9d0d26033c6af407b80be010c46884670382038c417878d11620ed44c78af900f624245008a71035e079c12a88c5155e24ea071cb85096624f43a489891a3624ec5bf8619099e04dc2c18cc10e821d9c06780e30002356c0bf87fe81c72e14458890917f609dc3818aeb0d52037e02a82e88193010c3a387490ae901ee57c86d680bf017c5378a7117f5017e4c4805f008620bc46886191645017e26781f1014e18b4333804311a217e41f483e307d61d1441a8af516fe099c03d878d00be010c33381f10c5a17e41f483e307d61d1403d878d1162234457a87490e8e20bc57c898f11422fec4848985096a10843528055047e344a02fcb85096603242da805f16fe1d145ec883511a22bd4316866704ee04bc5fd822518360c7c11f826b04ca190c21784a10a9e29dc07340c9970a12cc5ec88b104ce08cc12980c900aa23c43f640c9970a0c4425980a71a2603dc3c782b3059208fc08180c901c6037c0f78bc080bf2e14259824f0e06013c5a6805f01ed07be22d8a7680f723240f7404391a22e0c316807b170a15b43a287470e9226245bf840315ea07c466080430ada24545c140439546179c2ea83e900861d1c3a484031312273425f404384ce010c3a38749080626244e6404397f609dc0aa824f0d4a09a445084b5008623dc2a28a229547199c30384cf0bf126660bf8dee8adb01ec5c28a6911b501ee3a28b7f11ae1d243a384030cce234457a807b15462dfc46b87470e92133c5c1862d0622100c6608b4f0cce26641f48915099e3304316852109660ba42a28ca702922d9a03dcb8303e212cc5ec862d099e181c4cc856d00f52d3e381827718360942551c8d716fe2e0c0c08cab07d6092246bca69120d15b62598b830c5a09a446b8b4d0462013c03983bc857709ec00d8255057615b24fec311019610ba055cb831702029c15c89bf174d010e5c082530792010c05548c99192350a4ccc1f113f923465aa874517062e044f78c45120d232625a88a0875f26241d7477797020ae444d46778e8a2322322c6290ced098640c889904c10166333864480530164014452394e62af20f3caf91706119c5a78b550f1a06bc0f38a010a462a8a37cc2510eee1be2124c66704911e766b08d0317e21e72214c31908511c5e5c0873f0e2e2662368c6071969126600a82f71a750ffe1a78b8507fe102c57c86d111a109365c1824d1aea12621a2c3450cca15e2295c4d90cce14aa6f8c14d0f1a337626c8cdc8aeb26242ba4c738286151c29b420184021854127452b83ee14aa56fcc7315bd2b865708ac9158d03d65c084a901e92a365c084a911a921de43b826d170514ae1e88a8c84af14ac12b4ded8b0633aa68fcea5170a203c40b8d1f15f5373e17f8252888f0794223492d8c0e24b2655cb830572080c56e80a70c5a12cc1888cab12c6094c07dc0ff009203ea497c8e9125d34365ab8d0c9a8b05b422b4a0f970a12b4507469d8f7e1a72074c0cb01d10c5e5c283171a89163e0bd858e9b3b10d43b580a90c6a1b2a6a2c34d072935066c886fb1939317e501845291c3055c0a888e08c2f2e042a28547079212a407c8b9f0c2d22d65c184e5116a317a68ac4871b1d341615882aa99d7133c5b24b7594722dd24d3c4b5147203c23cbcd050f2d) (ReplayFast.packedGroup 6 0x8dc47086d515a612320f5c1eb0ab62e02059c607114a02ca14dc6890c6a154a0f5cb851b56051c50c8b8102da2ba430381370f762ff45e484cd16ba288c4818cf5019e04ea0a3c147170633845c082bf0f62010c314891b098e07ac14d8b7f008e2b5c50c85b714b6094c46a846d131a1b420f5c0430e51051e02184c7028e19a40fb856882d73a8c5c28c8b0bdd051e5c28dab17021eec02184c70c522dfc0fb82bf02d630b40b6865d0ca21a0c66286d119820fa46694043808629a44834043808608cc0a34043808629a444940f588160e4c25a8c1e808726245c280430f6222740a38633029603d415b88810f5e07ac216887901522dda07ac1470086131c6ed8b7f0f622e040538ad71102148c53a85b71aba296c4674043808619dc5c24043898e051c0b68633029616846ed8b81014e0b1c5bf852d01ea185c467804308de05a42c985b11b7914b60b68c0f0d26225425a855f1abd051e0a38221028e2e0c670852d17020afc5bf8b810966014c2d980f1013a011c32b82ec8b031eec6d64147828e29a448341478a5a16045bf8051028e05b468585b30c52240432b82ec8b0316045c08745181d16065bf852d00a612cc15f8c8d02da251a176c4c70d81051e1768629028e1a7a296cb830b0214b239cc83b0e71066e6f484dd0336354a296c52d0cee2e12296c16d17022dfc49c84a911aa0afc023894b0f622b5c44085b709c6296c296862892972dfc5c08939095223544a3ca190c52131c2f48d8911062a7452d887515b214544748b0292732e1460787490e8e1f6a488c6070e6d22963038cbe8abf2a7456c855f0b6e296a443cdf710ee37d23f5c02300420ab20afc15f02c2194a0b3c16702e6194a354c01900360ab2341ca9d14b616d45074513898e246c28945ef8dba2cca16dcd2517190966488825905b516a63cc87a08a272e0452d83c9138105fe50f817e86ef0f4420b8be2868b050435440f783ee03da191c89f159a144a066c0cd16550b9e11383db0bdd0b165c284b515662c6204bc097110506b64b98b848337378c6a841998b5213641a24191998234d2086ca19181903de086819b170618ac0c88acf033206b46d580f6835b2e1461581ad02b226920cdc10d03222b3c0cd8629033210343998683155e19d44a58c50833706445c28629063e06b439989b905cd06660cd819916822af42718886835b1fac3414191821a286456781ad104e22844a38941129a24e40c885d118a61d1c64b8d06835b2b3c08684d91432239c5c2811b058a06b453d8191063a1b1c1bb83230e8a209c2e8489989662ec46b24735913222944328734964b1d1c38741ad836206b2591ca5d1251155e5fd8b42821b2c8c1cf80550aae04321a2c17106892c8e567856909c60f8c21e87eb158911e60b0817308f12c862308a0a93832e0415f80f893072cc44c189c085d30ba45c0479d8f3a3ba2225cd99089524465c18b5f12212bee4bc84e495eb080c43e49cd9bc227345c1489191222aea51ec4b5147228f2495ca6b11550d3e1a7866512552b8e071824e8bf335842fc4adb855a3582557cacf0cea2af2551c2f5190520265978808895f18942578dc0951f096460b4981991619b22bbce970aed12fe4c084be939b354c4e64a779aa6366a119c633046516064c48d288aef16042bb48579a9e215a538cae315962afa537cae918812876106820b0e05050e2a384c7028618ac29b45719702026c07e85708197030406584348ae7138c3e085731575283e56c8abe94032b642c186788cdb2ccc590866c939b37a42ddc5bb0409265e312861b1721263e25a8bd8930b2dfc07e8db892db1ba477a8efc927b160c54e493395d225b248dc4c70bd1111e6d18da503be111c0ed4671970a169c33848f98f862af246bc2251b96280a2b6ce970ad91ed602a87b4886b10bc5fb843491a32e0415f8cba8557194415548cf970212a46c646959d321a520d6c1ad126523265b88798918b0ef41fa48b98b061df2443c98d131217b2347c3d30d1d21be5738b5a8aab07642aa43a38b66014c25683a280b7160c02d43458b120d121bec37d169a0ec2156c2ad189920c61988d411afd11ce18f8633096611ca2a6cd910a9915de599866d17e23ab2184cb810142014c1e4857684972e04053802a83e307c4333404f9702013c18441f1849620c40f848578f22293a418c83117022624650483582f60aaa418c17b0e0900be0c6802e80b3080c02c4829896a129450848279312263421e47e1943a11fc3b4476f8e721f843b747db85a6236a0f8c1f10fb511f65bf847d0c81005e5c28017002a0d2c5074047970203fc0234331866235c46528bd10dc5089e11380d08227220c0898252904718bc05948219a9e1e42407c79b03b6353a3e3cd9b040a15943dcc5bb0df1112e5258d70888b220c222844b039d1ed602987ec8f2b18a418f8d828f2718a45b4478f8f72330a079c62901e519c618f84b30ce11e162298d1e87330e645334671970a1c0c338824e8ee7378c4a94767877a1b4225ec4b5146212f239ec8e7143224da387ca31132e282237ccddf1a9d1bce5c188b10d951b5e25a84a914111aa62d48dbe8d4b0bfc6ab46a18a1e2f842854693931236521ddc607077506ee5c08745037508061008d71194a2f4460a454d849a36646528d411afe3052159c7cd0565))))) (q (q (q (ReplayFast.packedGroup 6 0x36ca12dc029170615bc5a18749005228c45c188191a0222c457888ef0e2a21a4658825b09c901be2ca8822808f2e041638ddb008e094c0a18a5b064210ac2da8c571a4d012e129804b00dd0fc600f857e865f265c19743ef8b662e0417684b311aa195a1f1ca4b19390f7619882dc87b73bf40af8106876b13c41d343a59ec20e921b8c3711ee90e9e604884e874b30247ba43a39e063c5a1d0cf0110710df67808f168017002c3ec43798a4e1f5a1abc00b0fad0d363e687d6868b3ed4429433b9f6a1662198cfb50f650906504824114150c3e6e18b8084b3226c12c40f5936203d2186c37906f90bc6006871e809b01345c242c594720b12173c89d08f10b2e40f8808856f196c25742ab8b06283a0d7c3e9035d049e26288608243049c090415582b20552032c64d00c900be1a9802e84e716342aa427181ee141a0f6c4cb03d902160ba8084828f26040b540f786621372071c0e3098a19ac0a3801501ed096663c8571096a315a10bc4b518f1025e31584c70a7631a41ab83550a8a025a0eacad30e11074e6348355069207520b4c5b3154504365c18b5f04b103de2c18873139d03263238168813f043404f8a551125027e01480c904e203dc6b5823300a2027c57140f7805235ac07b80c9170209cc241821711ce2b3c13885b3126e0c7c0e942738052239c567897f14322c0c1394217819211d40648acf042e239c50c8b02842f118c0148b83019209c40288b23042d09ce4738b3f0c8204544db4145866a16cc3d58141148503de06488a7170605143a288b300521c7451a80c911761a1c33480f6828b0324138833b170212b40a283a304e6193c32d8b8100a616cc18f862911aa0e8412983a5074e050469585510a6909ce064833b08fe014462a83ef1a9509c60148b850d8a09c43e1855684e300a45c2810d159e1b1455e8a610aad085e1a4821705cd091e2b18836813f138404f423389be10a20fec51d0f861f1425141d587b60c2a04bc3f1012d043606489150219068e4998b84833305c41638492821b03241a780c9170a068c4738199159e2cfc5c18819005225fc50c856f02fe2d0c086873d19e61d244b283c7116a1dfc0ea41a38192239c5678a19160611f2064c029019232a452f8a6117f628644ef41879706206457d40c9819200a41fd87bb030e1d1c3a48b83116220640bf8029159e206c33a8c651832327c4668ac70fca2bbc272874d03fa25e20c3c1a31702014c3a0802909b20afc0c3823313be0d341ee84bb14420bc41da8345179d068e0148b85048e1d243a381a31bf5096e3f18176848f03240148b85146228245c18d01103222c433380f7154a22fc18740c98cce2bd2061c5ad142212d40648703018508d63a2889a84672b3c5c1881902fe00a43998b3f11ce25fc04488d30f0617445148a33138627144e3874918a61dbc33a86a30e1a25e45638247150907f650b8a10818712d451880c283ab30644b78250834724243ee87df02ed061e3338d4a82772b6c77440e383fe132c5f2409f8b662e0425686370852052c071813b02de3012014c029098a027a0a3c66b18d20d5c67b41138d56103204fc11303ee00a404f86671312212c61681470a5e2e046d58b84822700a4089811b170a027c4c48a190b72328c5c0411396fe027c0148113069e19dc5c241478052199c63441139702061c49e83e30952357c3338c2d057e2eac12d830d0d55027e68b8028812f13140b8814b11522a044cc809709dd019e7478b851d461b745d240658b0e1802026c96111d60e4a014c04d00522dfc11080650c5216cc6708b8100a6144a032cb83098e1bfa021ca2d142e2832014c029009a08cc0a38043005218b465b816d040601340328745143217440ea8c711316261c03389050d461974328868115b222bc5bf8d0b0cfe11140d1803f15d6310426b406f8766044a033c09f00ce01ba032c029009a08cc0a38b7f103a01920eac4b5094a0a4a0a3c04d185600a202eca5f0c7100a6014874502da013402e8629098e0bd448d85b305da0c7c50c8c7116fe342c5238b8f120236ba02ec05d00522e0c40e87451166206450c85d10526261c51d8a2d0d460b2c130896b113e2b244bc8b3717262d243a8878b133e1af449285c113e101765bf804d00522e0c459881900860f8c334805100b901960b688b30f762bac3c689070d02310453585bf15b22ad4369803f0ff207540d1405d970607dc30381371b42021c0fe8d79046900a60268b81096608bc0a38b81057e16cc31484b300a601940b682ed1236195c02e802910e9051e0268b83170212cc029897d0152241c458867c828b0ea46d8404d80862e140a382711702051c053804d0f622e141398ae90086080c3168cb7099a2aec5e48293096a1bf40a283bd0aa509c63168cb71b5503361f18daa809b051c0b6827304060adc3168b8516fe21f445382ab0cba29bc30a8d0b1b562e040538c43094201345c088a708dd013613881cf10ea08dc25a804d019a30da139cb8508da19a46d58b7f028e0adc02382030c5a2e040538c431236190a138c11d04e209cc4e9446f814e0adc4c683eb1142081c026446d828e010c31684c708f5102e270812486231eec5788c3e846f0a4c3a48c8e83d71eec280404d896a269c0268b72828f2e140a38ae91706206453781eb1166210451c8d310622) (q (ReplayFast.packedGroup 6 0x138c5348203175d0d961ba8a4f06ca041c77e86e70905129653480ea89471a543ce442189aa0fa4210447b86ea098a237c46f197a11ea1ecc3d907ae170a1eec84916660f721dac20b041a136a131c3a5076a0d1413182dc891b2c6c4fa87bc84c70cc42788480842b0854131435b86b61a6a0a2cbb914823dfc42881450919124e62d8b1301d5123623e83a105b90cee42483750675120e6008851068a0b7419884f109010f7642688c1068a0dd424182dc86772ee41d3833b09020f72241cbb909020cc21f1c29907c60952225c54d049a112a0a2cf8302890cee7c0833a89033e040a2447f9ec2215223ecf890d190d167c4834487433e24304437386e60e8223dc5e7074111e62b183a088eb0dcc419446f8bce20da07bc0f7190d0c266b08eea838f0af40e38308883f01bc20f43f18cba11ba157c667055d028e1f580a2856f160c15b401980320fc2178c01305e107fe0ff8d6e812f2b5404b41af802206ba238c669052511be161812080132bbc004446d900a1c9a235cb3f1021118e5c2831f096616d430f84630a662fac5c7839d80920e72231c533167111464a787ec889f1a6c5fe42af89b20aba222c795005a136a1ccc2ff19f10cf63fe880107310abe19e82ae8873015451e442991d2369a20fcdf30cae2b64497851086a7160c2628afe80f30d4c03c8702859b3bd422188c0836f0af415882cd036d01e603c8ade881b2974654427d8fd609f21ffc9d9182d0f4e07b8de886830f4c1a040a38c52028c21c41fd965e07f467243fb97061c544348c1687df298447c43b7850a1a6c172409595521efc04a43b38f8a2af2079c4e314ba03ca1c0c87710f50c2e09b860700da0c2c69c427d8d5209f45c443719a1a2e0a1b1c94512610d6662e827084a32e0c128882b0f0e139219ccb8506320ce41cd435582da069a1a7c31f0c5214fa197c8e919e50c3e77e86a9020d0c2e6e781350dda1a82184c0550fed059e0a3816716650ba63e087bb06c50b9e1d989ca85cb16fc37b404b8f52012a089c4d102250b1e26788b91276033c2c181370c0e07dc0bd87fe84ff2ccc33687eb0d5209fc10242bf8d3631fa15bcad90cf10ad63dd8ac915ca2afa151cdcb14923424144880e84af372c12a8dd31b2235fc371825682cf372c3f586a902ce09fc67888208513221c63d8bca850f36d43dc835883db1054151418b831607b20c6c18d1a99097e7b1837084b72bc452e8ad1094d071653f89d08387070c0e28a0a84af377c6f48b83040a113c3e34255853220c211fcaf30d1d08d67708066846714a412b422f94ba23f2103c74305a504ee1ba88c106fa292409d8efc83a72aac63e4029898e00a204fc6b710e900a60148669013e074c4c48ca083a700a404f8bdb143231c436840298052027c613898903ea32820e7cce909b5072e0a085470a7d06c62ff867a835b2b4468c41a3918628ec437419981a61abc5da414b8216034a0a2cf890d21046e3a18a08821b117475240e399260b4a061c73f0e1d027e01486231701026e302841e812f286c451870880972b5c4b540478f522eb2014c0291ad6011c01480970096026c025808b0051026e5c28171023624f41038b8100a60b1c4bf8a190185012e02380970052012c1a781a300aa0ba204bc047013e00a402584cf170225fc5c18819012e026c0b88583153a038c5c285ad00a60a1404485d117f6325c25a8c49193204e408683c9045d0436260875b0cb21432071c097011600a204dc02916be25fc08d841d170a06b40d18d33146223ec5db81b1097e29ac46e825f135226ac1738254812f012c0148b8316be20645c0804712fe160c1a78b85034628c447d805504be199411f846b021a0ffa025cb81008e131c0a282c70332025c025808b0051012e5c280530096026c11a830e812f038c02381450cca025a0a2c047005225fc0a2884b0ba105160148b830ade011c2638b81069e2eac3328b8516861d2463381d281c7011c08d8b850052038c518897f1141038e5c0804701c6011c5d5858302362e1401484c70ade2d0c332823f0e920d542388c670615038e0718b82808f00a46b58046809718ac0b44047808e23545c084b3170a00a40458a8d008f00a4023804b18562e140d1805505d20c1459287491215012e5c08029008e012c029814517062d7c2b7881912fe0a1404485d10d4612d45148a3318922fec3408ae10f162b4c4bc8a8f030d0516023804b00522e0c5af856f10322e0414286a30d022b4c5648145145228cc5028979057e09842288b370d6a2e4c054828b16fa2a1c5458aba828b00a45c1856f050a1a8c3408ac915a62d7c5c0897f14261d246bb8ae7057e28645c084ad00a62e0c40c802908a20b940548105182e2194170828712f1012e0148b8514de0a142ab40479702131c02582c7029618ac02385b30466372431b8c83061205bc0e5404780522e140258a31098e011a025c029098e2e045c1881900962e1402985b3028a022425a81cf01fe0b945d482bd0152275c6978644839f012c1f78b84828b012c5c28b831032131c5c082bf0289012e5c188190052131c5c085210902096c2d982b7028a0ad40e7801b003a00dc6d883b700960e0419741cf87de096a0a2cb810b660adc256805309022e0c22882e5015203fc0808103028a18d430d8997182e073c2c6886d0512) (ReplayFast.packedGroup 6 0x2e0c3448dad107a2ada00cc0111766023c6098b81132a1814263801913de0ae41ef840d18d602bc28882f9036600c442e80ad07922b646e480e08033023c5d9801101ce0c1c5c2801117062ecc0478c13170202e400482b503fa2d5c45884bb098e1814412899504de1d2412089df17be287c00c8627030e25e432b8bbd029a305c5218dc7010a02a42ee893481cf00445d9808f17062d5c458882501ce056c3a3871b0e021ce44f340e7976600445c1808f18262e0405c81fd18d6002415a8b57116212ec2638605104a2654169867914022fb456980ad0a962c9c42e8d9f07ce00c45148865030e305c128814d0152000404286ab126903860f58b8481732e0c25d84c70c0a2654040858317be0b2c313409d97b202d2047c09d00222ecc4ca808f194202e206bc5b5016902e62068605098e31ac4ca8b8105720f7c40582f90a2202be2a38b81097602bc10b8656811f02740088bb3132a2e0c40f8009011e30443b488bd0e7e285c50f837101c625e45648678811f2e045d98b83103e00445ab83fb013a103430284c709762864607892914e629d405c8605098e023c00c80fd01ae122c24284150a22272c20c80e7032a142205ccdb70cae37cc20f827b0a222b6455688e91742260a05acc3d190502be25d8d9e815b03fc07e8df2813b199c294409b8f820aaa04ac2551b222e341e9407f9bbe2e0c74784a3020e1dcc5b840638cce0d4c50e877080b72bac69f402f946228644bf8a10802300a40318011005e025404d8c6103e202745c0817b170a15ec04082b90e0e2be4412807f09062a6c3dd88f7015e02b413b81550f1204e402d821f034a134c25c868f092a173c05c8417174e1cb448b8cf4815f1aec4938989141502b65c2870715f218b42308b210dae245c07a409d970a2be43a286d90326126c5ba872b0e62246426b409b840601646c08bae8023026c031802f17020ae404e8b85002217cc252401180fe276c008880a813b026c01784731701026e017805900c6120c37b87b71866269204ac06310c62bac69f802f0cce163a03cc4610de20a82031c02f00f2018c0178bb308e614045c04063970a2bc45d980eb14e629d40318b850db228e45ba86cd07da35b2031cb8100c501f615e82a880f300bc02c406381d6138c15c840d08ba01fc6358b130976018c1e8863301c20c6c17c83cf08b231cc209809a80c706cc61a880b006202bc56c81ea80af1d9408f404381d6081c249402f805e14ac0218b85094a2eca021cb8300ae207c0214057805e2e140148d911706377c29582550a9e235c02b804301d629cc53a80630c26382a031c40d09e23d747b68b850dba3a8c7478d910dd6002c22f881708863bd478e8453132611d4424884d081a13c45c280eb14ea29cc7ae8ab11eda11746bf86dd1d46110c77a8e8f1e3a36445898cff097611a42998d11040a293c2fc82cd06ea2ee424083a105ba11f47bf8a410dce3bf418487990d262dc46f184bc80af00bc5c28b8315e214ac5c088bd05921c5c1e3891317662e1451c86d91ada03ac1f68b0d0ed1010e263860b16f100be04a87bb005e2bac02180950f7600bc5548bb3098a2f5c534846714020f44054808102f62fbc04e86bf17022f7452c404398c2187431483e0805f2e0c04a802f00862ecc02b806280cb1d241694063903218a4263807c80af14045c04043856a0c7c5c1881911621eec40d817f19ca30fc02e82cf16f216d45778bfb07a218a46678645029a015c1e88b83008625e429280a915720ddc203840f1499015e5c089d5180d00be18f83d10c5200bc26c8b83005237c43338629012a22c43dd8b810e8a2bf40328cdb17021d1426c85a7199e199c28b8cdd0c520f4418f820b041a0a3c03c814f02422bfc02b81530afa12d405a8111141a10c45108063015902762598a6907a2110450084c509a22fbc3a0811280fb12cc18f8303013a12ec32b8a430a7a2e642d7859f00fa0d046c28511027a0ff41fb823e80fb167c2d7831f0966301c5f987e9087e10ec2c9807d01061bbc0db8b9705bd0d06306861107f2100436f4095970614d4259809517660c7c40f83d10c520fc43ca8c0713aa1814263862907a2152c2a381330b1a164c5cc8dc7036e202a089c9d509760d0204ac5351706044c2068095063e0f44314802e82270f4429a862906a20b3c3058756805f169c25986670a2e13646678b8f005e044a1a8c62907a20c7c3b587950cce13642fb85ed0812082c1a88b9c812b206c04a4535970214045d945339a2215346c888ad07a70f4c5768d468337066c4d78d468a5f0124479452d84e62e5a294c1f70ee1149e50c88df19e510a64de842916c1148e3de811f11ca35a4034898d0835147e3e08d1c82c7281c0b187bc832307dc15081790321147640e8c7f0b7d07260e48c168a2715240388cb88a1b2e0c4a480710c6a152429e45078d7225b41d145019312147a0cdcd0f0402066c5c043418682335a277c3cf049d13860ed832a81eb21c407a44df946e0a4a1abc3e306ad1376194835689ab153c1ab43e387c6153a266c44b0a9d132e53b85bb0df2159215fcaeb057d13060fb806c897f23041be8f091e16292477e89f9023e215c08344a792562242027c2b9009d0e961d383a5094d12be77e8375028b1b9c0a244a9909a0dd45dc84a7868a120419882dc8907))) (q (ReplayFast.packedGroup 6 0x3db42788ca117022ac46c88d11099a153446b845301c20c7c747800b09d615d4263840d1eba1a4c78e807f170626246948ee11c163bd46ef86eb1eda13c46508b811562364468884cd0a9a235c22980e1063e3a3c00584eb0aea18a42638693096a10347ae881f16623c7422e80eb19fe35fc5878095040a15dc23c8849109a181c07380f511820dd45dc848107420b7423e8f7f14821b9c77e84a316e2148c43481c880ff3a94303807f0c0e2e0c4c48629098e12d450c878110ce039c5a88b47161e19e45008ad314462d942a48cdf0836210c121846c80ff03d46e28849109a33fc04a8205149e03c403f83751afe2ee46e684810b6a0e8466782dd12a6291423e406380c626340fb86d080ff2e0c6948f6d1eba3a3c3758ddf001613ac2ba8ee11b8a21244268a4f01e20dd45dc848107420b7423e8f7f14821b9c77e8cff00fd03d665c863f144626cc28840e79706207c3c0886712921cec15e80a91ace108a070ce8f1b22002c275857513123284688840d1eba3c745c28ea300ce1b7422e847919fe35fc4248095109a081452781071dfa0e8c1ba8bb909020e8416e847d1efe2904373855d149234243d081db1191026e770857701e211e419d4063805236440088a1900ba1da46888f1d1dc200ac5c180630ba202bc7ae8e8f1c161bac6ef800b09d613342a688d708a615d404d8ea5132602e46bf8c150e52194432e8bdb17022ac477a80e101ce28643b48d111bbe33fc04a40e7840a09fc527847901ce21241ba8f5d04c628643b48d111bbe2e0c77a8e8f1e3a364452780f514321da46888d9119fe01fa07acefd0dce15747848d090c7e1e84223815f0f3e33fc5b840f19dc215dc52780e79dc223041be83db0c7d0386705827b135e351c102827f149e11e4424813b198204dc3038263196a0fa44058c350562198c3738efd020e0ab413e821c81733bd44ac87a915ae131c7b68abf0c5213c42da861f199e152428980711b8a254c1ee409b8e52194432e8e0b0052004402e80630056364450c87691a2211746bf8c151d1e2e0c3758ddf001613ac266854d11ae114c2ba8b81156217440578f5d1dea3b8478e8cff07a608142bb8479109204dc05c8d91099a153446b84530aee35fc5788ddf170609ec4d78b7109463bf41d1837504c61b9c0ee809b0cc502e60708f1d1d1e3b8477a8ddf17061bac50c87691a2217440578f5d08ba35fc6c88c150a9a33fc1e98205099a235c2298577001613ac2ba84791092181c6ca8a37142a2e0413180e7143220a46d18da51bca20344098b37098e18a418f852304f202e410740e796e2128c77e86e7179618fc2638cb90ef6288c4d940e186ea23041be8a491a123bf40ed8b71094502e632b8bc6815b36443cb879b09463bf41d1837504c61b9c2ae8a491a1213843d0406380c626340fb86d080c70044770802b1dea382c0148d9117061bac6ef805d04aa153c46b845300ce286478e85d10ed202bc5c08d111eba2ac40c8865d0ca233fc7478d91001613ac7518b850dba205c23c884908ba35fc60a83d3040a293c0838efd07460dd413186e70aba3c2468487a1088e232202ec6670d4d00ae015897f143201743b48b8100c6080c15c84190f8205d40bc8cef0ecd018e0088a1912fe01743b48b8100560a145758b830f1a2d7c28f86810c3a2b644bf808913922d9420d405d8cce163c4bf8d17005634a45c1402b802200bc5c2897f1c162864014805d00c61a4c65084b51702131c015862b0eee37245ec82b91906094c2da8dcd1b2e179408488e905e6337c104880a80573a3c6c8897f04aa13542758ca117022ac42a784f1098e344434984b5081a3d745988cfb1eda00bc7528b850dd228647708f1d1706377c46b86eb103e2d5c67f84530a6615d41028577048e21240158b8316ae207c3498a3314520a346e68ae512f2276460b402b9afe02b413d8867100e305c15e80a9138e2474015841b01fa0f2447486570626145405c8510815b3a3c5278ddf17061ba47708d910ca6058c03f8b710d721e7c05640b98b9e14f2056c3750f5a0512031c02f00c62e1202ec011005e2e144bf8e0b143200a402e80890ed212d451984c7170202b4315877717b20ae44238dc9016a195c12984190b6a2f9c29b87c1029a2afc56b8ac915a6042447482f30836202c35a80a501e201543da82230fe502b6014801112fe17440578f5d1d1e364412a84d509d628643b48b810a9e13c42638089096a3db40178ea5170a1ba47708f1d1706377c46b86eb08a615d405c8e8f1b2225fc12a84d509d6153c46b84530aea00bc7528b830dd6377c50c876917022ac427884c7170a1ba47708f1d0f522b5c00c8abf1eba16d467f8533040a02b403885490d8102e66bf86e3017205944d787811a8e08142bb8a4f048e2124426834505ba0cc42408bb906ea1ae44eb810713b2300c63b8b9e817336444bf825509aa13ac2a788d708a615d45c186eb1bbe28643b48b8115623444044802f1d4a2e143748ee11e3a02e467f809481730814056851511d2272420d40af94321ccc6548acf038a065c62740ad9eda15dc5278247109221341a282dd066212045dc83750d72041c6678952811f275c1ff405d805e018c5c240598eee027200cc7a914321ccc091805d18c90046047801117660064630899516a61eec02c8033104a) (q (ReplayFast.packedGroup 6 0x442ca803d0e52194432e800b12fe181c09b8cbf193626b428783cb01661524095800300e228841ec40f59b8a2124426834505ba0cc42408bb906ea2304086814680732e1c5fe400b81ae345c3d48039035a1e5418f800b030212ac2b086510bbe02e440e8aa1187e09bc2da885b049d002e68b80390c52035c1f886eb1c16002c10287a90e52131c5ed86510da203d440e8c3f154231c430f869d1442042c4d140f59bbe00a45588cff0a6502e61f884b3009e30dc1278335152100e606b87290ca219745ed8011084212cc68b87a90f2a18a426386d1131a2b5c55f861f0a82042c2ca880b033a2d9415889cb06da0da46e884c28017002c06b818105721e54405400b9a2e002c39486510c52035c1f88039098e2b4459f81ad0f52004455f861f08c6042c4c686b111a5002e06b80291b221bac6ef800b0072345c7058f5d0172114c1f1822481733a947708f1d05c6347c64580b88073035c68b87a915e21ca430e804717fa2b64328865d005200444528629063e12cc3d48c9b01660dec01c804901fe03d403a8ce70ad605343c68b991006121c31085410d9204464e588f281ef00b435640f580720ea402480ff00ea15ac6f540e79eba13c406240d7970a345c22e40c59dea3b8478e8147149e11e402c80ab909212a202ccef51dc223041be830f0de901360628712805700e41d4875880330214096814d0352200c3fa401180560064412801113123a3c0148059009a07c4026802b170a36ac5c0809e80b331843498ca1181e12d45c087490e8e223467f84c715620b4c21687db1b2618a46bf8b850b6a01646c883571312328468884cd01ee117c2da8ea5170a2cc4169862909e22e0434984b5081a3d747b68a191dc23c745c18ddf0dd62fa404a8ef51b6a0c7c30f890f199e15d40a689dd0a461c8c3c88577149e11e442480ab02e61dd419689e30e420c9434b8724815732e44a980f1020e12ba04fc2030cce1314303818b031a1c12026c04d00562e0c00c801113122cc450c8667013e00ac02680190022133c4c48b8303f6169c4588825121a1d1c3a48b31063e14340f38ad70a4d027e0bd8583181e14045088403013e15bc607874918cd027e5c084b50f2a0c7c314835319ba145c381854504ee04b406b8bfa80c722c46f88062809b00440158b8500522e0c00c8b311312286450588950e8e1d2445088b1009a262450c8a0b0e8e1d2436d404d82f62bc404f877511be013204fc5ab1bda33b435b404d8432259c4a0809e8033006405581ff098e013450c80db07761da206dc62b098e080c5c08777057212cc053804f186e2f6425081831992040405a8651016317ec37740af913a28643a287690f4e2d8c4c388aa8157013400c8203005200ac68b87bb002228644ac889318921a045358a6d09c617444ef829315b20b444c6898b075e12d4073829d052a18b4070896301621d5c45b84d70da6186401f8923079a21d466686e5080a2c22026c019040600ac68b8029170a0c440f588db15b2138c316808f07762e146d58b810572029c2718af10f7628645088a0b096a294c4468c3710e231e432b87ed029a084c29b8bfb06420c5446f804d12ae3082047cdab1702148446d8a191892044462c8cf50155006668b802b056a28645c188190032277c0448009111628a404781d512f100662638629003226343038756803300a474780111dc200ac68b8b830dd633fc6ef8d9107c6095446b80f5022600646bf80db1d4a18a477a86e309e2131c7b6800b08be1eec50c8f1d0ed2282c44c8b811a2202bc55883f11eba0f4c6da85751326181c6138651053a0a545cf811f1b2235fc371825507a6059413d89af1806198c3918b331b8a23043c88364823f026c3c887231bca195c30f8a23157d036e31484c717061eec50c8dab17021e5406d898d0c0e1d5a06dc4c7116228445058063029a1e1c042864517f60e240008b01049d00667478d9117061bac6ef800b19fe0f8c12a88d708be22c440c87bb1dc23c7437d845d0032338456b890d1d4a3d744568abf1a8e2bbc6da8575132602e44bf80da82272e0c68b802b116220643dd88931892174444b898d03ee20fc14d40f59d1e3644005845f04aa22c43dd8f1d170a3a8c36e8521062236ac0f588db15e2205c77a8f5d170234444568ad909c62ac41e98db500ce11e442481111eda13c4426834505ba0cc42408bb906ea23043038c27026e03d414e8bc28223236c4bb8a6f14d6125a06dcd010e8e1d245c188b114321b8456b811111ca237c5fd825101b60b843614111836a0a0206bc5c711be35a420d406392a2114202ec26b1b9a138c30f402b80ba00ac03180d713121a4c65084b517020ae40888b81014e0ae4206862d01d62bc42718d97083217942e987c10ace18bc5d34111970a06043ca880a81af017410180d7131a1b42084cc3f09f6187a073c62d04062414328865d0d362bac172861d057e1d5c5c085fb0572029c2598add08ee24745d3837f071a14b2070c2671701035e02e802b002228646ca8769096a2e0415c80d71702029c15c80d50c5a080c5788d97083205d40bc857319920ef430c85cd174e10cc190838f1afa255c15d40d7970a06043ca880a80ff1ea456b84c712b2035c55f406380ba199c2c7405d80560044014805d00c62e0c4c48d291dc2382c77a8ddf0dd6) (ReplayFast.packedGroup 6 0x2e45c28007011207ac56c87bb175a131c05382b9014a004404c805f170201cc05c8b850112001c0f58ad911b61eec5d68af1098e0ae43a48bfb05a208b412c80b3011e092a052c293096a294c5cf80b2811f116467340899702017c101866707e60efc1f5824880e7001c039897f01ae030c2e84073800e01cc01480d715d60224047801119d2165406d408f8e8a2bac2538b16811330cc54b878e80e7035c02f8203000e00440148b810572029c04780890466017c315802904060ae40538a5101ae2bac00387bb012e01cc04484fd170a267422d8bc911b629c4298829309be2a4c54484b5145617246ee8b37111227da047cb81011e02945c240d780be080c33383f3000e00441df83eb16de035c6d581271709035e02f82030cce0efc1f983eb04922e02061c7490e8e0eda052c2b915d61eec10180a5116233a4089408f840618b404740a58c5a029c23b8a510f6901ce15c8029035a022444e8aeb040618b40538a5100e61d145b1878f03dd01ce15c84b3014e03ec3168203137e2b0c3bb811304a601cc4fe8a2f0c0e142a051c42701a9026624785910ca206c2044c8b11032232c3a387491215017e003801100be2e045c18ce119d2165406d405f800e345c3dd8011007a2e0c0448b3f0646206c0528d0112fe002461f8ae501862fec13082410d6a017c4bc866116960a2c5678a790cf102265c180071a2e00440448b850132028c04b80d715ca2e0c004897f098e22c440c8629121e0534272886510d6017a06bc089170a2e0c00885950052001c3dd803d11620064016800b0ecd028e4bf8ce9005a002c0e783bd01460bc465a89e90c321de2061cae5001225fc1918b3f021e238c0828661183a18ec39a40a58022001c1328b85005a1eec01e88b110321e5431483f1111e02945758463121e187c4c683e9077a01cc61a8acf0136232c0d08597066a19bc5108a0a814b001c3dd8c3e81371d243a38c4e803305d400c4099802200b42638595000e00a43dd803d116220643ca84450c520c7c1f884210016073c61a8129025a02144658ce10d6606a40a687490e8e0f24401890b0d16363c3fa87f7091e16d430f80550822150408840899a2e004422e8034800f1fec0034087970a030c1ad4057840a0d6402b820480772b5c55f400b805a0ed2003c00b000e2cfc07a400b8076002c5c180070406345c04387bf0f6e2692043ca1918e2042201dc00b000e345c5c08b83057200ec20c8b850f822eb2003c00b170600440038ce90b2a0c5c21b88ff186a021c2e54039898e18bc31888e91af5001e0038039146a022201cc00b170618b40038d1700721ddc03f4039805e2e12003c00b1c16004400380a5002216540148e0b1a2e002c0708007013200e45c286510cba1bec6c8803b1a1e15344e6809b19fe2e32052ccff1afe37840148d9104aa1b8c61480350335026e6928d230232045c09b8607060100e637d8d91147209541498cff139a00e43a9874f1a1e0b6a04cc00b170618b4101890507d2035a026cefd1eba11e41d1884908f500ee5c1862d04060ae405389bf0966043412e80fb07d60132003c01100762e14210800b1706035c328865d0b2a382c0148d9107c609545b684531d4a0eac68b80e105320b0404c80a50052004468b800b01c2382c6c883e304aa2db4229803b1d4a2e142108b8301ae19743288099007a0eac14c82c10c5a3bd41018097098e001c55f809b0f9209d42e2880b186a053415e8a3f0fe211544ae824e814b33a408f8aeb157629b44d2862d04de1d0c1de84db08e202945b5411f9dea3d747708f6d1b9213c4055813703b9001e7ae8ee115d62b94577861f1eda150427880070155026e55d8abf0f921f442e2869d029a084c2df899f148628840a5409980221ea43e084368077038451c8d1705261cfc3a180290db22bc4008800b1c16095414c82c11b220f8c5b684530baa2e0c31682030b2a047c09087c1052205d40bc857317fa2aec66485bf1eda026c26d831f078a026449081bd07221f2417680b509f200ea090c2a9057a00e421b409b89e23bd47ae8f1d1d460b2448f809b01cd047e10188f105422d6430e8d8a81c3002c5c1820317022b0c15c841900ee18b40bc83bd01c22e1457885731259044e5c08b830c5a080c02783bd01c1043e35880d3144211aa084c629098e042465a40578996015c138410d8572060440540ab9e3a205c0a380aa81b707dc06d400b801600442ca8ce90e522f6c06dc8ff0ecd026e0b0809a815711e446080aa81af080c3168bd307d6241204acb8509da10e41c94035886e330418b8c348017345c01a800b170220743d487a7154100d601a800b1702131c50c83bb0ed100e63d48038806b002c5c08035146a022201ac0291a2e002c5c0803509e2131c7b68e0b1b22343c266822508a6377c7ae854d09aa035c3758ee100223bd418f8629021a036c1028595026e181c65f89ad021e33fc04a410d8f523c24785851313f227cc30f8b9914ce171201ac8bd012e1ea4575878d083a147463f81a305b204342e283c305a223b419e82eb006a1c2c66387110e5e2d243b040718b2a03fc1cc83c8801701c40058b3f01eb25fc66c89c9011101fe044898f00fd036e17180da805703fc01540db9e3a175407a40b9898e108405c801301b5043657587a9103a31fc6314071898e)))) (q (q (ReplayFast.packedGroup 6 0x2c6308b8303e2002c00380090f762e145e68011005200243dd800b15d62e140dd8007179a2e0c4f740118022002c003800903f600f42d5400b800e002401c862900160c7c0088043005a00a43dd803d098e165401a88b1003200d401c80110016010c0168009055e01cc02a4019809e123c2438795076a11140e7808502ea04b40928019195a05340d486b30c3e200c1e489cb1a421fda027c4c7007a339c2ce80d30cae040c080853d0b5e167c0378b04806b00440038989098e00e400582af170600d402e4039800e002400880710072013c4458cb2807300240388a2100be001c4c48bb70022123c032800b008600b45c182b9040602242d7859f17ce00e405881b301420f541d6891d0a3636f45cb811d0d4901c603280110b2a001c4c484c700862cc4005803d022a01fc0058011007a04540038989098e010c5988633187a01c44c48ca080e31ddc038407f97062c8c673859d00de173c052807199ce0344641865704a62f9c3528413163901960088009000e002c1578cad113a013c5c187770c6601fa027c9290ade01942c040439702001c4c48ca0806b001c4c48ca0801700a400487bb002200f40038b8515e206ec0218011007a00d400585aa8087236c61f861d14e629d45fd8cb30b3a028a01ac009170a00a43dd8af103762e0c4f7400b800e002444e85810e8e1d2436d8b848013001c00489891a522e0c1018aeb14d2002c55d87c105520ae40438b808017199c3b84009800e004401a80430012123c243804f07e2002c0088035000e02bc027804314ba00b43ca867915a2073a005c4450b2a002c0ba812d16b203b42e98300809f004401a8007001228844c48b310086284404d80070022002401a804313121f8404e84c708b202545c1881f144228445198a29009e2cc43e587cf012e2b2c4bc88450d62181c39b8c9b00e1027600380af0819013e0088035000e002451089891662010c508809b0022001c057867914ba16540048a21091226245088a3314522c5458784e31662010c01a87a9012e2afc2da8ae5013a18ac027409d970625e460b89c70922303404986b111d22dec07e863100de173c641409b805a272400581cf0922024c17840959b2e2f643bb809a809f26243f08abf08b21ddc2da809c8013010c01a8007002200a40048ad9009e1e54314831f096600b44478095008600d40278795002200b40048ad1039d025622284210016073c0428175025a2d64205880b0f521f240a685eb0ba60af40e38d3d14ca0bf41cb404f802200f40218035000e013c008803d008600d4057800705962e0c101862b0572365c20c865d0ca2178467380d30b3a1f0405d833504a630fc1898c3a809f02642638ce701a61674080810300de174c2e785fb0bae0a9437782c319062c145a2827280731ddc15c84c7070e0e140508bd9009e1152004c043006a02bc00380110cf2138c52e80090f2a108401e80f719ce167404d40098022001c057867914ba026458a8a7514e6138c4c48043006a074c05a8b83001200f42ca8ce70b3a0454069806f0cae040408185d30b9e17ec2eb8a430dde23c41528c83029a2afc15e803915ca025427240b5800e02bc33c8a5d09c6010c01a80110eee365c673809b8ba601ba043c00713123282021c007131232845c04035800e02bc0218b81170a00440438d73006a2e140578af11b99021e0458b8480872e145ba8043170a021c04d40b187d20bdc54a40af8cce1a9a052c1330a8e14640cf405d970212cc5ec80a70eee27843198c3d0cae02d4129805d01d1028e673822700dd0166078816100b1026e5788b7501c62aea04ac86510d60f92047c667199633045b740079766001a039c8b110322b4404d88ca809f195c54840078022001c674859501b5001e00380af009d017e4bf829680ab1e540e7404f80e6017c0088055009e16d4578808997022e140168777057218ac2638ce9102a02d46e483c90752012448e83391b51013e008804f12fe022402f80070052131c2ca808f012a001c008803d009e25fc0448b810f762eb45db8a2119ce16740594095970a1ddc5c087bb187e2aec10985d1111a1fd404a81e3005502562ca84c70165023e02a801119d2013c4bf808900e6001c3dd805f011e00442ca84c7009e25fc044805f17020ae400387bb175a2edc69988f51442096467380b2811f2e143bb8b81005a026415c8c3f0ba2131c5c0862b17f6000412780a1123a2794081810100de02c405a4055898e004404c8b8100e6017c02a8af101722e1202ac0110132013c5c0807300be02940148007012a022461182130f76013c008805f00e622343f6805517020ae42b880990406029c25080d5014603e425b8425085617c44f28101066a050c58282530a7203bc04740a5860a02e45c240958022001c02f8073009e02645c082b9014e02e45c28af1060a34cc47a8177012a096402a887101f212dc212842b13ca0cd40a183c104a6023e17f8336809f001c044805f00e6013c5c287bb175a07ac56c8af10c3a2e0405382b900220294014805f00e6013c5c28007011207ac3dd8b8105722bc446d8bad011e084c56c861d002222343f680550ae203e44f280b2814b0a4c25a8a53173e02ca027cb81014e0ae431582030f2a0c7c02784b3111e37745b98bd91522052410a408f8022026402f8b8100e6) (q (ReplayFast.packedGroup 6 0x1945c08cc1000e2e8c0fb8667170a00f4163860707ea0fa40478c0f0e921d1c36d404f809e2e0203ec06519462e02032cba300c9016e07f8bbe809f03fc5e2404d905e00a437940158de601f43654009970a1b747518e8f1dea264c23a8373088608d2002cb7f002a1bec6d28da31026281c6f18ba300122e140268a19009e31d465488e7159e00fc5308937000a16d409b808717460054026804f00b632a45308a5f059e0e7c50c8c7500122e140fb800703be36946d181e5135e281c6f18de502ea05e40c78c8101020ef431486c1144e0c7c2fe8b8f0ca2022a043c009170a013400a804f00b6286463a803f059e1bec0d084f50d81001661f87bf134a0b4418e8b811b2a1b1c4c28245064e076c1d8800512f502061eb897f13be2ab4324404f809e001c0fb89ff011a076c0028da51b461b9404980330c0e298c09b8015174628640048b85135e281c6f28aeb098e195c5ff8511010219e461c88e90f761efc3e987d5152616fc16889a50c7a26f45c0810d0421013e00381f713fe023409b8015174600245c28de517fe013c6f286570b6a0bb2027cabf0f7e1edc04d84c70c0e379400381f713fe023432b851111d23db44fd8a0703b600140398da51b461b944ad855914c626bc0048b851bc601344a98015174628647478ea517a2372c19484dd0f761efc3db82e91c1626946ef84eb1a222e5440b844b009d0206340805f8c3a288a027c95b03ee27fc0498f5d1746372c3dd87bf0f6e1f4c3ea82e91c160b446ef8453137a25541eb81e9040a1274062404d83ee001c37d8de513fe00cc02c8595011a0bdc67c403580660132004c0150df6002401a8275009a021c21b4035801200540fb80070df6379401a800100660162026c31700b100d65788c310d36138c61f830a8013001c6e58bd10652292c5d1801504aa280c78e81f709ba281c4d7863f0df635fc6f28da51b463a3c36e802f1432117c77a805f026e298c30384c11dc21b944ad80a11d46205c027815902b6262c04e8d5d19fe0d1c6888e0b006a114c0b58a4f020e3bf4373804d01d6138c58586570011013e0508ea314961bec003801500be181c09b84c103b600146f285591b4a368c37281f713fe024c5318ee11eba2e8c0178ef51b962f44194825514061374747845f14321b7450389af0c7e02040ae8157130e237c696899f012a168c5fa8f6d170212d451b89f9009e18a45ff8315085e2ca40f580a71c16114c12b80aa8143001c00a8607026e13040ed8ba31bca02840038a4b0df607dc00a805f13f6281c30381370982076c00280731b4a368c372895b0eca298c77080331eba2e8c0178ef51b962f44194825514061374747845f14323c744d7863f1afe05640a8815b1316070c04e84970ba233fc1a38b811a22382c0e0810d006a114c6ef8c170baa15dc0148dc5109202b2050c081130e237c04a894317fe3242040caf118621a6c22784e310fe2d7202fcba314322bc41af8bad132229843df82d1012a250c0234015800e1bec02f8b85058e00f4333817b002a2e8c6d58cc11701017e0fb80070df626bc05082c700be13245d182af159e239c50c85d1010233ca02fc6fb1b4a368c409880d0142001c1638ba30cce05ec051805f014a2822051cb810e82028a052ca2d14762cd2051ccc109ce312a050c6671312263421e404f809e123204eca3915560a4a04dc9a51701025e0fb81f30ecd025650c8a108117127c258407982fa1e941504015801a0054623405f8e8a0a8201ecb7f008e345c5c2825b008e14ac0238079011605ec02f83430b1200f42c2866703ee20d416189ef1706341426c85790b36025401481f91312325204ac3b90b4a302c069408b8cce07dc65189ef170613244588b851746286447384d9104e312c450820f0d3223c457889411581021677088c1051212fa03cc0791702025c0fb809b008e199c04282bd116e0a9a042cb8502ae05445c086d91472075c54f4079970a011c5c08085011607dc3338ba302f601e2045cb81170a025c36c804703ee199c0ac815d02f6022c04a8af681372e0402381f70cce1d143b84097808e199c0fb82391706021404b882f0eb9025e0148989165a2a9a04ac3830541022e15e88b7053d021668b8047970a2b3c023898b130e113a023cba3008e28845058b85159e07dc5fe86790f7e03cc33a81bf14fa234a023c047170a2e8c0454047810a2b3c5c28047159e2e8c5c28a3905261cfc3a18c4e808f2e0404a8b7f03ee2ff402386790f821efc3db88f109c6295420c82d10cba194404480d30c520cd406e83c901ca0c54065882c812b2dfc00381f717fa011c3e088f10cba022409880d3034e02dc0ec86030461022601f803d1bcd021e3e08bac810b09945c2407f8f8a297c24b407b800e1d8c61a407384da0e045c14071962a19e2037c9bd0c922d94617842880cb2624650405f8b12062202ec00716fd016661a843680af0adc65f40398a8e04d45bf80390a15015601b81d106a900c601b8031082e13ba027c9eb13da1ef2021c583136900e64748bf4806b35fc02b40338c0e01ea016cef50dce157415185a880532c1c5878b11098e2dfc0168b7f000e00a2016cbf514022d92014c1f713fd0066065844d0a22031c21a40118066303a005ca4f1dea0162004c51114460cba003cba3000e002c24c8009000e) (ReplayFast.packedGroup 6 0xea00ec6551b29005e006800307520c7c19f804508ba0e6c2da803a802b00542638629009a187c01d401580062dfc03383eb08420162006c0110c0e131c006862900060c7c32b8015122204d411880830a6e013456787ee802b181c263800d04a6195c17f8d62801b0044035400983ee1974312803880072e14004826516fe0044001803508ba2e12001cb85000611746bf400380122e140018acf0e7a0fbc11b893f187e01fc00e4003970a000c22e801880072dfc0088b85001236ac5c08cc1098e00bc31486070f762bc41558023197e000c04880df03da00c406c40039d1e07dc26380110c0e2e1457880090f760aac65f80231b5634446c88c15026e2dfc36e8ea31b96093416a834d0402280c22f881717022ac4017806700da31640ed8253179233fc53b828700063db419980788013131c5c2802f1dea18a436e8a191d4600443038dcb1e3a2dfc705800d000a07dc04d806300823d746bf803500323b841f48c7100f60b5c7478d9104aa2e04688841905aa280c04582b9182a114c0048ddf099629dc4c98167109202145278375020e00b4039401383ee021c0c28456801b07dc01e800d002601ba007ca1900bd000600c8acf000205c404480428003007c00c805d159e00cc2d98349005200ac027805106962fe45c1800f00020c6454a82ef0a0a13fc00a802114aa34dc1d9882b002e094c0a0834e805700644738137159e16cc1f78089110a13d43608a551a7e25c454c8dba8053006456780470eaa17443a38749189d007e31181f503ee02845c0401797f2017409b801f011a01b411485db0506005c6ac402180ba04dc2de80c90bb6361a00bc04f17062e140288021001e231c00b89748033028c5bf805d026e07cc0b680551746286430384c7006607dc0478097013a195c28888e9160621d400c802b049e09bc052809f0051029655e88f9112a0b442e84029839a282c62480290c51028e0b6862306ce07dc5c080a194321da404fc98d00cd02765bf8ad91446005432b409b80ae11745c2408b8566022c36e881681332b643af405f896a12cc5d88a0c8047181c578861d0046017c55f402d9dfa00b2014c02916fd00c60188b7e801f0174007405b80b62dfa04bc007098102560058c26811f001c163408b94060acc3c24007800e2dfa043c00b012d01e600580e680e7002c131407180160e92037c00b0ecd019e00586d080c7002c5bc40578016345a027c00b0a05011e005836a8083002c3ab4039801617d2015c2f30cbd00a62ec8511017e03040b78a468047033c3be4021857a22cc5c084ad00a62e2a00ecacf158900664418354802b00dc3af400f80660d24127400b898e01e45c0801103ee2e8c0078b7f00422e140118629005e011c4c48d95096a2864303800b15ae13da005c00b026e298c4ff801d062a15140498bff00de14dc33c807100322ff40a68b0f0152029c3e08014801701e400881f71746003c5bf802b00422e142788c0f0c0e35fc09b8a6313fe130400587470e921f6a005cea3170a1b747478d11049a00446e582d506f20804501845f102e024c7708b8103ee2e8c0078b7f005e3bd40238f5d1312365425a8a191e3a00145588e0b1a8a114c6c88067001203ac60a884919fe119458584cb0f32128c01c823b00161eb43d083c904a60dd42ae8c370006018c5c18ddf03c20dba011c00f005e1292010c021001e00440fb80791702262430384c70c520c7c1f8802319ca00a45cd8057161600e2014c00f16fe01e401084c70c520c7c5c083f1004626245d18d95096a303c0fb83c9186e00a4027800f16fe01e45c0898900420f242638629063e0fc40118ce5002207dc303813702ea05e403984c1118a2c2c129829104d60adc020407397020fc42638011198207dc303813713fe30d40ba81790982024c17d88c504a6183c6368543052214ba027c04f04d2373458a8a7314ea243c5fd814d0bd6005405489d90f25013e014802b001e33944c48ba31b2a12d450c8b7f00f200440fb8607026e1b3c53184c11506094c56c8003009e01c451289a100e602a460b4027804e19ca040cb8111a20bd41e44023801e2e8c60788951312365450c8b7f00f22e0400881f70c0e10343e087a911e217ac20c8651056204dc53189ff0982024c5418a010b1a2c2c4dd89c908921daa010c00f1746303c03c8b8103ee181c00e80230042131c3148545144602046418a430b6a053433c80711ada2afc58781c10f820ba400a4081801e29a433c402b801e01340408ad9010e00440078079170201340408ad901162afc53483f1063e162c2638b7f03ee16d420882ed09e630bc02d8b1f005602f4605408b95b2013455e408797fa2e12040c0791702003c5bf8cc1009a020401e8421045e0162040c011098e07dc30380810022003c5bf803500f22e04043800f16fe004422e8034810f2e14259831f075201241cb85b51b99020603580b280fb151404c81f703320a8432e810a80f326245d18ca080cb013446c4063874e097c23f84811efe0e8423e82dc809b2dfc3e087a9086d00b637386e9005900460038b7e801f2e8c0fb84d91312199c0328b8100fa2dfc0038a19198202042d384b3063e021c03c8607013e0fd45c183e91be2023c5088011009a018c28b80a90ce21514027800f10b1021e00381f7058e192c4ff408196fe))) (q (q (ReplayFast.packedGroup 4 0x372c4de885f126e06d44e48a7d047a3bd47ae81e1001602b2007c32b14ad001e56c895f000e2ffa000c0030c0e2dfc2638013001e1ec4000400f8026286431480030c0e131c0078053002e2e02007c003001e16cc50c831f0c0e2dfc2638015072e00644c68a110002253c2744019801a000c18f800f0b6600541cb802f16fe131c30386291432005c0e5806900022e0450c8b7f15ae13a411087e706c617a40b4803f079201d40d58cba802728643148607098e004c0208c711701005600c8015010d00660068003001e131c18f86290b66072c50c8b7f072a36ac0178969170235544c8801913362b5c11088e90fce24c43a585e9035e00fc12783c90e3206e465d401798e2010200aca190c52181c263801518e2010200ac0250006131c18f86290b66072c0068b7f061a005400c80990e7900565bf8003098e18a411085e9010100360fb800308422dfc03383eb00b21ea40088607002e01bc09782310f46000c00683a900ce2634263831f003a005400d8a2106c20d7422c8c7104360e745c0401b801a006c033898d14321da200dc05b1701005600e801700de04bc00a800d0036019c4c6862900060c7c3038b7f07160e24032813f06ba016c5c082c5019a316c08d873f19aa01dc03e401d88ba000c00683a900ce263418f801d0b6a) (ReplayFast.packedGroup 3 0x1400381f702f205d40374005800228643148003063e181c2638005157e2ff400b85b5121e2e0403b802703ee01ba002c0010c52000c18f84c7026e2dfc50c86070082025c55f896b131a31c44148bfd0b6a333c6418b81009200dc1cb806110e900060088dcb0002364419484dd001a286474786290c0e3c745bf84c709e21ea43e087b7184a1efc3dd8d7f05a2382c09b82d7000a07dc031804109d608ac64e8ee118e2024c5018d951702344422982e9156230542ba8b831bbe132c2b6857719fe119434a84a308de141c1ba8685000e2b1400588e911ce23942888f5d0a8a01c43b6800e80173b8450c8e8f0022)) (q (ReplayFast.packedGroup 1 0x450c862900060c7c008860716fe131c04a8651001201040258abf08ba263400b85b50c3e20a45c084110a82178c32b8049072e0b9c4794005826e) (ReplayFast.packedGroup 0 0x15c5d1800515ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800082024000000800010000000000800a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800082024000000800010000000000800a0008000001820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800082024000000800010000000000800a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 115, 156, 175, 202, 205, 213, 219, 235, 250] 0x4000800082024000000800010000000000800a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
