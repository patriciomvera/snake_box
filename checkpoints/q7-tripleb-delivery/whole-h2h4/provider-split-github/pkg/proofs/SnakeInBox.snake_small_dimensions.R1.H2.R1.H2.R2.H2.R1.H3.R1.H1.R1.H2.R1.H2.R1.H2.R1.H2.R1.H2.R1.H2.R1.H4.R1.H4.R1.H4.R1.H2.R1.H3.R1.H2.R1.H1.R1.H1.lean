import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12263d272)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x152e9e28e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61b43582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235464859)) (.fork (leaf 0x17a2744d88d) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x141852)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e635469893)) (.fork (leaf 0x1a228448889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1706d929e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x13e84c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15a2444688b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1616bb296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe1bc35867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17e27c4d897) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x144858)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x188f0a2ac)) (leaf 0x1b633c668cb)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 54 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x129e4c276)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15a6ad292)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1b43582d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x141e7c284)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe619c31843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1aa25449815) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x153876)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21d42a835) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10e615428)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1376674cc)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e2344668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x14d86a)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021c43786d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d639c718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14c691520)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1dc33847) (leaf 0x7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11a62d26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 44 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x125e44274)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2022043c841) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x156ea6290)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13ee764ea)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x102139) (leaf 0x1e635c69893)) (.fork (leaf 0x16626c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x176ee62a2)) (leaf 0x1181c5)) (.fork (leaf 0xfa1d439865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x134e6227c)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1646c1298)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644a889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43a869) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 51 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12de54278)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x19e32c6384f)) (.fork (leaf 0x13623445883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15e6b5294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba3546689d)) (.fork (leaf 0x14227c4b81f) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x144e82286)) (leaf 0x1722d452895)) (.fork (leaf 0xea1b434865) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15587a)) (leaf 0x1a232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11161b268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a66d280)) (leaf 0x1101b1)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ae354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14e8ec)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61d439853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f891) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f69728c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b627c4d893) (leaf 0xed5d33a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2c4568a5) (leaf 0x11e635270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a8c4)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3746684d)) (.fork (leaf 0x1021fc3783f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x148860)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13de744e6)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b635c69893)) (.fork (leaf 0x16625449883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1736df2a0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x133e6027c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d855) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1626bd296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d81f) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644b889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x18c7112ae)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d638c6586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12be50278)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x10c159) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3446788f)) (.fork (leaf 0x15226444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x15ceb2294)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x154878)) (leaf 0x19231c62889)) (.fork (leaf 0xea1942a835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1386694d0)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234466891)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x168eca592)) (leaf 0x202304588a1)) (.fork (leaf 0x1021c436851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219c32849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1762744d88b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11c63126e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 38 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13b8c6)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x14622c41803) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1498e2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1b435865) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1428d4)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe619431823) (leaf 0x112a23))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e634c49853)) (.fork (leaf 0x1aa2644a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x152874)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1cc32835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x10d613424)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13666527e)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742d84d) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e2344678c9)) (.fork (leaf 0x13e2444788b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1656c3298)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10116f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2bf)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762b45588b) (leaf 0x11862926c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(start h 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12fe5827a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19e31c4784f)) (.fork (leaf 0x19623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14b866)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc5089f) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x145e84286)) (leaf 0x1722d44a835)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x185703604)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722a453889) (leaf 0x1358ba)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13b66f280)) (leaf 0x16e2d459893)) (.fork (leaf 0x10915f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b6354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14f86e)) (leaf 0x1c631c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844e891) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x150e9a28c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1d21a432829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d81b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3446684d)) (.fork (leaf 0x104a07) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622b44682d) (leaf 0x139842)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 36 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 60 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 45 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12363f272)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x760d419813) (leaf 0x19a3144684d)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x153ea028e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d673282)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b635c698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1508f0)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15629c51883) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13365f27c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x161ebc296)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3382f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x147e88288)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13225c4a889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1578fe)) (leaf 0x19e3346588b)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d22c454889) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13c848)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3446788f)) (.fork (leaf 0x15224444809) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15b6af292)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x14267d284)) (leaf 0x16a2cc52835)) (.fork (leaf 0xe61ac31843) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1aa2744c895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17def42a6)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1d432835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1111e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1348b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x137e684ce)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742681d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c234466891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1686c9590)) (leaf 0x118a2f)) (.fork (leaf 0x1021c437851) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14ce92522)) (leaf 0x1822e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1762744d893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11b62f26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 48 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x126e46274)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x20220430841) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x157ea8290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f6774ec)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1776e72a2)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ce12422)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x13f84e)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742d84d) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744680d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x164ec2298)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2bb)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762b4558a3) (leaf 0x11762744c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13d8ca)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de33c6588f)) (.fork (leaf 0x13623c45883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x15eeb6294)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10a16d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1be2844f88f) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x145683286)) (leaf 0x1722d452835)) (.fork (leaf 0xda1a432825) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x184f022aa)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x15229c52889) (leaf 0x111e1c268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13ae6e280)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ae35469893)) (.fork (leaf 0x16224447889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x16c6d129c)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61dc39853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14fe9828c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21e434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646b899)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x11f637270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 53 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125643274)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x155ea4290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e6754e8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xce19431823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e635c698c3)) (.fork (leaf 0x13625c49883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x151872)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13466127c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14c868)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1422644a889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2b3)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x13683c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 33 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 47 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12ce52278)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d853) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1922a444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x15d6b3564)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1942682d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4b88f) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xd219431825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1816fb2a8)) (leaf 0x1b232463889)) (.fork (leaf 0x1ea1d432835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x110e1a268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1408d0)) (leaf 0x1e22c456831)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1a233448851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1696cb594)) (leaf 0x18e31461883)) (.fork (leaf 0xee1d439863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1c22844f899) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1468dc)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21a433865) (leaf 0x72064))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a32c6284d)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1388c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 49 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x128e4a276)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be344678c7)) (.fork (leaf 0x14624c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x159eac292)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14167b284)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a6ed2a4)) (leaf 0x1ae32463847)) (.fork (leaf 0xea1cc2a835) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1131a5) (leaf 0x10de14426)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x136e664ca)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x165ec4298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x108a0f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14be9051e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce18c23827) (leaf 0x5))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e2744d88b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62b45588b) (leaf 0x13783e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 34 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x130e5a27a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc718b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x160eba296)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x146685286)) (leaf 0x17a2d452895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1568fc)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1622a452889) (leaf 0x113e2026a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13be70280)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842f851) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b635469893)) (.fork (leaf 0x1a224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x16f6d729e)) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c63867)) (.fork (leaf 0x14227448821) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1478de)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1d61b435863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2b45282d) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x122e3e272)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x15369f28e)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1d61bc35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ba2744d88d) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1418d2)) (leaf 0x1762d459833)) (.fork (leaf 0x1021842c821) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e635469853)) (.fork (leaf 0x1a22c448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x150870)) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x132e5e27c)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x19a2444688b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1616bb574)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1be27c4d88f) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1448d8)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x104177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722c454889) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12a64d276)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21642a819) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c6384f)) (.fork (leaf 0x13224444809) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15aeae292)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x141e7c4f6)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619c31823) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1538f6)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1101e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134838)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x137e6827e)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1fa3d479875))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1a233464851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1686c929a)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021c437869) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14ce9228a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x87))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d81b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762bc5588b) (leaf 0x11ae2e26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x126645274)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x20220438861) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1576a7290)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b435865) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2844e81d) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f677282)) (leaf 0x16e2cc51833)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e635c69853)) (.fork (leaf 0x1a62cc49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x176ee65ca)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a29451825) (leaf 0x10ce12266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x134e624c2)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744680d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1646c1580)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1722844c889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2b9)) (leaf 0x1d63346584b)) (.fork (leaf 0x1021e434839) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15e2b45582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13d84a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be33c6588f)) (.fork (leaf 0x19623445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15e6b5568)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10716d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e2844f88f) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x144e82502)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xda1a432845) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea35462855)) (.fork (leaf 0x16e27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1558fa)) (leaf 0x1b232462889)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11161b434)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a66d4d8)) (leaf 0x1121b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1141f5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14224447889) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x16bed029c)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x20238440861))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1822844e899) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14f69752c)) (leaf 0x1722d454839)) (.fork (leaf 0x1d21c434865) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b235c64859)) (.fork (leaf 0x17627c4d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1da3345686d)) (.fork (leaf 0x1622b45288d) (leaf 0x11ee36270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 42 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 53 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x124e42274)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1488e0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63746d85b)) (.fork (leaf 0x17a2844e895) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e675282)) (leaf 0x1762dc59893)) (.fork (leaf 0xce19431843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b635c69853)) (.fork (leaf 0x1a625449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x173ee02a0)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x133e604be)) (leaf 0x1622bc56891)) (.fork (leaf 0xc21742d84d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744888d) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1626bd578)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1ac2782f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e25c4781f) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644b889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x18ff1862e)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c651278)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1a233c4784f)) (.fork (leaf 0x19226444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x15d6b3294)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1b43282d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4d897) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x142e7e4fa)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd219431845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2744a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1548f8)) (leaf 0x1a232463889)) (.fork (leaf 0x1ea1d432855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x110619430)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x140850)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e234466851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1696cb29a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1822844f899) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14685c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219c32829) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x138840)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 52 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x128649276)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1596ab292)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1ac3284d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x140e7a284)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba35469895)) (.fork (leaf 0x16a2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1528f4)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f1a5) (leaf 0x10de14266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x136e6627e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1a233c64851)) (.fork (leaf 0x15e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1656c3584)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x10716f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14be9028a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x20238460881))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e2744d893) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x63e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62ec568ab) (leaf 0x118e2a26c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(finish h)⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13065927a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de37c6784f)) (.fork (leaf 0x15626c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1606b9296)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc3582f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x145e84506)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15687c)) (leaf 0x1d236464889)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11361f26a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13b66f4dc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14f8ee)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61cc29833) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1c22844e891) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14785e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1422744d895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2c45682d) (leaf 0x1398c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 42 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a844)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3785f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1546a128e)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be3746d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13de74282)) (leaf 0x1e62d459893)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12e25449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x172ede2a0)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16629c51883) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13365f4bc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x161ebc576)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x104147) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d81f) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x148689288)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1422644b889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18bf102ae)) (leaf 0x19e3346584b)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d22e454889) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13c8c8)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x102159) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be3446784f)) (.fork (leaf 0x19224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14a8e4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14267d4f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe61ac31823) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e6f52a6)) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10fe18268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13866927e)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c234466851)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x168eca29a)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437831) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b62744d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1a23346584d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11be3026e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 58 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b846)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642a819) (leaf 0x114a27))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x12622c41803) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x149862)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b43582d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x142854)) (leaf 0x1e62dc59833)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e636c69893)) (.fork (leaf 0x13a2644a893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1776e75cc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1cc32855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x13f8ce)) (leaf 0x1822c457891)) (.fork (leaf 0xba16c2681d) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x164ec2582)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1458da)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22e44c889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bd)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x117e2826c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12f65727a)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be33c6384f)) (.fork (leaf 0x15623c45883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15eeb656a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746689d)) (.fork (leaf 0x14227c4781f) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x145683504)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xea1a432825) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1857032aa)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1622a453889) (leaf 0x111e1c436)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13ae6e4da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10115f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ae35469853)) (.fork (leaf 0x1a224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x16ced229c)) (leaf 0x1a631c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744c821) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15069928c)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d21a432849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23646b859)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622b45282d) (leaf 0x11fe38270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 42 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 53 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x125643484)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2022043e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422744681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13ee76282)) (leaf 0x1762dc59833)) (.fork (leaf 0xe61ac32863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ae34c61853)) (.fork (leaf 0x16625c49883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1518f2)) (leaf 0x10f1c5)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1346614c0)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14c8e8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1a433847) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c63897)) (.fork (leaf 0x1722644a889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2b5)) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 33 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(start h 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12d653278)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x19e32c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15deb4294)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e2844f897) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x144681286)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xca18c22825) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3646a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x181efc2a8)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a432)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x139e6c280)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4780f) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14e86c)) (leaf 0x19631461883)) (.fork (leaf 0xee1d439853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x1822844f891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b859)) (.fork (leaf 0x17627c4d893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3346584d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b45582d) (leaf 0x11de34270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b276)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x159eac556)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14167b4f4)) (leaf 0x1722d459835)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x17aeee2a4)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21d432835) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x10e615266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x13766727e)) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c2344668c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x165ec4586)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10a16f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14c69128a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce19c31847) (leaf 0x85))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17627c4e89b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x1378be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13165b27a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13a2444688b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x160eba572)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x146685508)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1887092ac)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x113e2043e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13be704de)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6354698c3)) (.fork (leaf 0x16228448889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x16fed829e)) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x15269d28e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da374668c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 54 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b621c6cc6117e233321c4cb6716d2073a1c3ca53149a074a1c1c3e107ba2b4c1c0cc8519dd0df62dd857c86bb16f4673435795c60d5a1adc457087a0d661f483eb03950d161a28abf06af2b9c0e943559086368c41e435398de31942c2435194e229d40e7434f99ce09b469d8268869b11c45718adc868f2914674434599d62aec0d78abe866b0c74199c3df07b6072a18ec36b05010c6e1f283e303950c661de83c303a10c5e8e591da84bb0974802431584ba400a189c25d20010c3e12e8ffe861b09747fe41f783ee3c5a185c1f71e290c260fb8f12860f07dc788430583ee3c3a10ec21d1e110be610e8f0685ef087478242e7843a3c0a16fc21d1e01089e1138ee685b7089c77242d3844e3b8a158c2271dc10abe1138ede855b002c76b425184a23a12155c2511d050aa61288e80854b094473f42a3845639da07ac0f51cc10a8607a8e5e848f091c727429d848e3932125c24b1c8109561258e3e844738c412a82231c450a5612a8e1e852733841a2414999ba052205ccce1017102de67080b681433374050405599ba0152146cc85050726945c14281889e10f213ec6f7197e2492137c7a7108109864238795100d097e80b89a7203109767fc80011ff5095e5328a6919f5024e049808a849f2dac5b681ce8483201c6c28804845f395c72c809f8d56027c67542279db607a476e421d9dfa1ecc77f42159dd234d4775420b9e323c6c3e941f79e1607b478640f79d923b1c6968e9e80173a24005822b04a23b0c07b8e751d0a3a5c005825101ea3b0c07b8ec51d563ab474f8e931d06095c73840f79d66399c68e8e688017097407b82511d0e08ac73c824f1cca091c72a821504160874113822f03ee002c8ec91d71bc9002e0058df283ef07dc700422f845e382a113c2271c31087610e8e288417082c71c42158482391a07bc251045603d4123824b1d363a747458e851cea39dc7348e611c9e390412f8223042a38847118e1d1c2203dc707425f9c621cfc716425d84a208ac07a8eaf1d623a7c7448e971d0a39dc12bce5f1cae345c72c425584aa38340ec8e0e84ab085470842519cf607ac73e422b81ea093c73140f584a209541158223042a38cc71a8e2d1c42388c70e8e1101ea383a12ac24b1c8509461238e50849f093c12582411c89093e1238e52849738ec0018e3c848f39240ee8e4a8483082c1158e36841708741058e26843b089c10e8e16844f08bc1138e08845f08bc12091d723aa378a120c00b1be108be0fb8dfe8457082c1118e24841708741058e14843b089c10e8e06844f089c11591d523a63782115c00b1bdd089e0fb8dfc8447082c10a8e12841708741058e04843b087411191d323a2377a111c00b1bd908760fb8dfa842b082c7018215043a473c8e68dda843b002c6f4421583ee37da105c20b042a47448e78ddc842b002c6f5420b9bf207de6708df4801733746f340098012360c00541f58012360400541f3801235fc00541f1801235f400541ef801235cc00540078012356c0054005800a342c00341ed800a342400341eb800a341c0034003800a341400340018002340c00141e98002340400141dd800233fc00141d9800233f400141d399c6337c67b41d199c2337467a41cf99be338c67941cb99ba338467841c78016336c00441c58016336400441c38016335c00441c18016334c00441bd9842002a0ddcc1f001506e660d800a836f26ec00341b59372001a0d9c9b7000d06c64da8006835f26cc00341ad9362001a0d4c9af000d069e4d68006834b26ac00341a39352001a0c5c97f000506064bd800282fb25cc001417992e2000a0bac7c5000d05ce3e0800682e31ef4003416f8f76001a0b6c7b7000d05ae3da800682d31e1c00141678f0a000a0b2c7830005058e3c0800282c31dfc00141518daa001a0a6c6d1000d0506367800682731b3400341358d96001a098c6c7000d04b6362800682571a4c00141238d1e000a090c68b0005047e3448002823b1a1c001411b8d06001a08bc67f000d043e33d8006821b19e400341058cee001a080c675000d03fe339800681fb19c400340fb8c72000a07cc637000503de318800281eb18bc00140f3800e18b400240f1800e18ac00240ef800e18a400240ed800e189c00240eb800e189400240e9800e188c00240e78006188400040e58006187c00040e38006187400040e18006186c00040df8006186400040dd8006185c00040db8c16002206bc603001103562ff800881a7175400440d18b9e0022067c569001103362b180088197158400440c986b60012063c359000903161ab800481770d5400240ab86a60012052c351000902761a78004811f0d340024089862e0002043c31500010216186800881070c2c00440818612002203fc171000901f60b7800480f705b4002407982d2001203bc131000101d606b800480e7034c002406b81a20012030c0cf00090176066800480b3032c002405781920012029c0c7000901460428000809f01f4002404580f6001201bc079000900d603b8004806700d4000403180660002017c02f000100b6002802d000d00ae002802b000d00a60028029000d009e0028027000d00960028025000d008e0028023000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x133a268d14d09da453a267c51309ca14dc2b544cda33216ac8cd44cb982a3342258ca0f1b862832210caf519f508868d481f32355028e4e48a9513062602050c03b013e0064020803100661204053815112820ad40fc8ce6804335c422140198442132c11084b103b200ec020803d013e008414b829f01aa1b040018023001a17bc5f58cbd00320884210401999d211bc05c80bd0182006400e80a30606028468c89630fa205f4263815112760fc425a8837100a051c041823a899717ac677408381060c06121830087e300f401d804102a224fc49c87d112c62fac00181d9001a2f745b6824f085a1b6c1f886950e4a30f43b08767074e0f640e9880502d62102263c17d0fa22fac5968b370856200c40e8bdd08522a4412744b782d605b43ff44b1844212dc01e80310082027c0108221096210842f787d1197a2fac67486c108de12cc5ee84b5100611fc67344b78bd633ba25ac81d103605f2259c03d0fa22fac01d8041000600c40ec800d16da093c21686db0d2a227415e894102a21c9c4018b2d166e1d943b083d889630884360809f096200843608b59086912c6674846f095617ac67744ab807600f449880410dbe1c9c3b08765014e2cdc596800303b233043e68951124a226421683d917d6200a252cbeb13861f6c5ec44358cda04421a5c89b1132073a110c03b013e01040188221164a0eb40a88941056a07e467342218076027c0208031086a00ec04f8023001a0084360834b19d202e405e801901460284237822101b600f4020800300662cb459c8b3708c610f467783e112c62fac3e8842b100621241ec84290ec220743aa4435814e05444a082b503f2339a216ca91094910ae38287110eb110a6424884d07b211e456c8af519f60ff66568cd087e30bac67342218076027c020803104422c941d683fc84430d2c67486c10076027c01e8041000600c4019822108de24c436f80a70e4e2cb45988b39166e118c3b2876119d610f467783e10f9a0fc21fec43502a10fc61ec8beb10050f66426884708f20e9c0e9429385260ed21a5c02116b21b04018866d022208844b1817d8ea636743aa411192a21b7c3a940bfa34e467421640b1a2de2fcc8b840a792621b7c38f402197d600843e88404804302c4674803f02222fac01d809f009e01040188033005e076401080b108da33a2010c3b708260ecc2408c0300420eb44e68a0f0fa22f645ed8cb902fa2d8c67781cf094202fa010c03b013e009c0118033002200341f880a1014e0a4c010834a817f1b9c38f40b188420454088803f138600f45f580b10076027c0208023006200cc0ec800d09020f645078d1b0fa230245ec8bdb1bb205f467783fd09421c7c1c18165039e1b9c214401b803602fa1fec93107ea1c7c0b286e5039d044e5af828c822317bc01d809f008200c40198113022211b4674411389020f6468d8ce68223044c01d809f008200c4019811107fa339a088ccef17d6118c25580330076118c04f803d008200c40ec811108560882255c3d91a36339a215cb5112621c7c236842a88e3084c159442b885605843e686e508e2200a231cb2508c512a63e88be087e310ec1f8843e894f058440043fd8076027c02080310066346c24a80310226346c058809f07fa088224ac48107b3125449883d8894b2a340e743fd96a200f4020846d17d6076400689310f9a0ff4215880302c211c640a881308e2073a251cced040e16642c144a19282127e10382b4892b0adc242c94102a31c7c6ce871c822705442f7803102260882241c3b708260a4e4d3829289032ce4592843e84430acc11082b688ff25041cb445f87061e443ca81cf03a627244c18a0e870720046d387fe82a3339c01d8041013e24c4058803303b2003422f846d19d2054423f85e719de0ff45f585e719de33a43e6838288ff2fac23f87cd013e076400683fd070511fe677849b0b7610c4676447d82ca073a23ccc77190233ea238c9bf133e28fa232c4c11ac2130a218ccef03fe10c2231cb31167233ac1ee843c88c306bc0e9443795b6374456a4433836e074a1c1cc09138632ec1278be082a300ec020803d006624c422f846d19d211c40ec800d086e303c5f581510bce1184677415199d226941d6893107061c7c38e86e519d2303c2178cef134a1f34401884719da0fec0a889bf039e05945c181ff192610ca0a8ccef19d22694524838702a20e3c56a83ed192607fc2be446187fa10ba22fc5ef07b110e66748a411b8628fa21bc03d07e90eb649883ac886b250415b4345868a33aa219ccef07f610c62cc8584885f0e24146442da35e46948db91ad238246d48e491bf238e0c5a215c80110161ffa214c43b07ba028405b80a30bee02f2210c5ef0bea10665f587d11812105e4e18bd8882733a41db8d63076510162f78c010809104666289cd17b110162f585f519de2d7c5ee43b7876e33a2200c46d19d1051e0a38cec816302c467343fd95221b9444d869487f7123c24a828d19dd0fd649887db07550fbe2c08cee87072cc459c8ceb070610f21ecc3ad087e1b7c59c871e87af26fc1ddc987141d0eb659286ed0e3d0eae3288beb10010d9e1b3836103950ea667684bd098a01f427481d0874f2b4c0d38ad8874707a444287910f150e86164820705710e663d68838872f07e415e439193462b4a1c7cadb1b82) (ReplayFast.packedGroup 6 0xc422f8517128214fc23f4517807a0104001856505da0bac17885550d6a30245f58b550cda145c26545658062117c2ab44359262250429f847e82332d5409684350232155a2b0caf115b915763368b5512a21b7c2658559825a04e43af453f9a9e0ad228bc847096e20ea265c1d3070e265c4e18a4a88bf00f401d8041000600cc49887cd16aa029c1d689510dbe2cb45988b370e4e33ac3b2876107c22fac0b8880303a621344cb847915ba2bc467d80091962132a219c1350865045617584708187268c5c140b9a29a453c5ce8b9f03a502de3b38b5c814726946428516814324c4175847e80332fac08a80b7022a1b04018853f005e0064019804f022a104c67483b318260edc061803b007e1204050803d0082000c0ec89310f9a153c4a8838308be05c409c80d503a6051c0518cef0172156467781ff0d82167411b824d0b060f9c13e455999d61a744c48a0f1392073c0b08165060102e60198019022a1b0421d83ed01721cf41c7453f8aae346c05c44a19262128224ac1d313122b0a13ecb45071d028e4d3803303b2004424a827d11360d2c1c480a2892b269c360843b04a633ac5418c8515ad04566738019006600c401f803d03b2000c01d804101862fac08a43d789621a9434e83d7131212540e981cf108e1f2c402449589621a9424a44ff98a236e462b4115822a1b042ab8d1b0cda2d3c178817c892b1a741eb8989039e1e340e9445f89021aa43518ceb08be094a08ac48112621f3408a817119d613fc129c43f1ada10ea061c033006200ec0208019092a1204061825319cd12d63e88bda816f1b0400c804f004e008c019802f0022003405b44b3a12642a2242c7d11812270c26b425384a6121415a44a3a21207bc88540dba34a036a061c0330076010400c8481014d02de06180b6881f12c40e983871312284467589c1081d120e6b7858488fb123c2bf440f87ba10ea08ac93109620f5c4c486a50d3a04521a4c533096e2e22181c9310dbe32ec3ed834b124904560e781d30faa05c205cc019009e00cc01780270046004400680b90187120c061855d0691020e5438a930875006601e803f0082000c0ec808316aa006423e8b550d82045420782970bde32f4181447d8bd633ba207c6fd0e1614fc25943038fa22fac4018171096a03545ee8437049e150434b81d2860315042af8b88844308848d740db844246b2060c40f19d500665f58018803f1b84390401d8f961eb41d14019806200644a889630aad006600e8041007e00ec360811501060a5c001803d0fa212cc0b8854f0272074c2af85410062006423e8cef01aa0e0c2b08555003e33b42768ce6803b000c018803b008200fc01e8019010611f467781150d8205f43e884b31006207c14b817101aa0e0c011800d0172030400e8303094615040e986a30d4a33ac0a38557040e167406d82b5046e355c18044a399de2b5456d835d07da128a276c48909d911f63608115052e1f44259817101aa156421b429392a2258c2388ce6803f33a404181150d82013c019802f004e008c0ec8011001a02e41c780c30242062c00f8b890692304c149418b831611f22b1c53f0eb115860be84b30ab5157e0d881b51419156e40988251005117e34d845e8ab31b0414b854103a604e435186a519d6153c2ab896309660e0c0a38ce719da07e412185a9046d155e15b8d4b0565153e49886df0e4115060d181a5141910d621a855512c6339c0fc82b2852f1bfc38682970a7f362c3ad446192621182263c33119d912ce37e870b0eb112ae1c389c3142111863ed8170885732c463f895519a105c64018171100110a68cc85af23350fc65c28dd7171103560a680d4853f1f6c65d8bdc852f1bfc386875881ab11840e94083885217ac6778115001a008c36080b9018200741818b550852035400c803d0076010400181d9010617bc214408397d61f4465e842b12c60a7c14b817d098e05441f8893b096a20dc4028147010608f2215c03d197a1f445f58041006212ac2598bdd096a200c23f8ce6885300ec02080310066147c67786c116aa00f401d8041006200cc00185410a7e153c0018041007a00ec360811516aa00cc018854101b6258c5968b370856148c54984288a9f153c0a8455596b219b40be454f92820ad41298ce688532fac3e88803096a10a22a0cb550d8214fc15b8d4b056514fe49886df014e1f341d68727165a2cdc54987650ec20f645f588028a6f1b6c34a453382ea05cc3ff452396722c9421e43ad875a029c59c843c8a3f118c05384a102a1145e2168ad288c311840d98a0c89ff1bb44e08721142204e41c344fd8b3a160a276ccef0b7610c2271cc85071e0e9c0a681d2881f10346b0840e817f08847e48fc51fb63f647f48fe71fee3fd412e8315202a404c8119021206240bc81f8fc1207a41447eb904d1f7a419c7f290631fa641f47f990791fc60c4c84a8ff1202242a4187901f217a403481690d3203a40ec873902b209243e481c905f220e411483a911520b642448929071214a44d484690b922924284867915d216a438c8b590cb21ee45dc86f9105230243d4889918b2206448c88891312242451489791592282459c8aa917522c645fc8b9918922fa465c8c3919f232602fa230c14d08c1138613b8cf889b3212442044d797b637645ec44d39092213467d44cf83e2))) (q (ReplayFast.packedGroup 6 0xece2cb848f0b110eb656e843315a50e8e139826a80f3098c1348079071b09d40e8433196022c140e94303846e345411d412d8d3a1c7a08fc86910ca33ea066c9c9039d032e3708b1e809f46648cd84cd18ce33aa00ccbeb003101064208d8b107d006600c87d1080900fe57c8af303a500f64a883028077272c5b58bd6806716a4204403197222e5c67d402f885a313200cc03d007e00ec0278041000600c4019802f03b200640968cef17d6128428f80cb19de03343e88170819733a41db84130766304c4d380cb096e14cc1a48b8519da2d942cc82070661032e2408cef0942147c1518beb0706074c08f8ce7019612044c189cb141d032e0e7869d19d6094c5a280ca86872dd456b43318b0a16f467342a38ec21a943908ceb0dc2094a14bcb6316c2073a066c481019a103c12986a519d504b60968ce682f30ecc674412d805e0064019803d00620104027843502f233a41db84130766304c4d3812d0f4e0fc45f58532825b2fac0198019009e00bc01d8041007e1204018843502a2000c096418b9eaa3daa0c0cfa304f23e920bcc03b00820064019803f090200c401e843502a2000c0ec8beb07ae33ac12980cd0fa205c20a0c7cb073104b606a8c85010605e46cc812d02822b720bccc8509c62b5c5a789a7076d059e6428a8d02cb268c090cadd1b322b5a00cc03d007e00ec0208003006200cc0ec801919de2fac25081210fa205c2090cce716aa048406541418a82074a090ccef09da33b2065ccef17d6118c28f80d5013e12841c1812101962fac06a81210706153c3b081d30282260c4e58a0e819711c4109816501aa032c1c7812d03a6260c4e58a0e82cb073c3c88793023e33b40e98599025a1a9411b838f19d609141f3858282c32b0c6754141823e073a090c6bb02420e3a08fc7ad02ca3004180411d823e058c0e74119891e10c207ac9a5181e10e2066c9c10dc228443908761070d032e0bc8181141d02fe42387cb0f1a201200cc01919cd02c62cf823a808b13d467c403782ce129a00ccbeb0031009e3d68b82803300c401e8435008200643e8817080330f641d68b55023233a4236846b08ce30040228f4f007a3c9c0188f19006e3b1c15682271d1200bc71582230496091c07a82a304a23a5c01d8e9f1d5608bc72e8e7305563a4c7538ec11da60b6c77d821d03ee3c9479c80411c3a0a547178255053a396c73782a91d1e3a8c75e8ed105a63be417c830b1e463cd47a68f610032399c73582a51d1a3a8475c8ecd05623bd417b83091e423cc47a58f5d1eee3acc75a8ecb055e3bc417383071e3e3cb47a38f591ee63e2c01f8027009e000c01981d90162258c2ab40b1a04a3d3c82080b1017e10d41c1809f19d2033405880bf086a0e0c04f8ce91b261bfc5968b370e1a148c14b8ceb0aba1d5c1f0811d03a6156c3e8824f10062124426847907fa33ec0f98af115ba26744c983b5039e14f41d1879319da16a42ab81f9046a0b8c06540cd81aa1f444018849109a050404f84350a8210dc08e80b7019a320463b824f19f607d46528ccd071a2f746318ced0aae051c0fc84cf05c6138411b40cd95ba10b40b0855705d6033441c414183a604b435286a3086e33ac1a18557028e07e41da82e3056a14f41658cf90b4209dc11b40cd8e5a1cfc39040b794be02da065c2cb19f102fe26584a322f6470c21a8383215a027c87e8fb920ae33a47e791b120d640cc89c818b04be32140e991a3025a1a940a681410d461a5c14b84e319d6426486184371f4a3de41c490ed150e2a4c4d38557028e07e42148f852232435c21e83b505d60b8c1788f651f42114467691271e7a3fac7ef8f6f1f6a46ec2d48f8f1e823e0411b8f9b1eaa3e5c13b8fb11ed63eb467c8f7d0a7203340658f9322c2453425d8fa9017e0cc480443d996aa0464674846d08d60f645f5803d0062010421a87d102e10f6601e8031005e00ec0208033009e000c0ec8beb086a05445988ceb0a460f8459b8b2d07b21ad43e888031092213423c8ad915ea33ec4b0817d103a0ff21ecc43502a22cc4675852307c22cdc59681d307b21f444018849109a11e423f43d983a610d41c18151166233ac29183e1166e2cb425587d11006212442683d90d76117c28b874108dd145e23c8ce907fa33ec5788add0686264c1da81cf0aa2058441c446f8e5e1c9a22fc72d0e7e1c9a1d6c11919d200c401d803d086a010401f8003006607643e683ad16aa11b4235845f17d605c222fcbeb12a21b7c2ae81d30f9a10d44018849109a145c2a780d50a821d9c22f855908f1117e56e8a8d06050eb608c8ce9006200ec01e84350082000c01981d908de11ac0a883ad0dbe2cb459b8a930e4e1d943b08beb08bd157609681390eb115660fa8ca7199a30a44924517886a1f3440188491b262cb459b852319d60f8422f418b895632144cd8121085a062c0b08b828997460c0f89184895732144cd83a715ba1aec21983891719117e4a887cd02e2200c0e9884d08f2117c23fcc0d1336158467d445f88f2117c67d8af115ba264c181445f9962334208cc031007a10d401f80410066117c001811917d61f340b88803109221343368b5512a21b7c2ac81d3132e157460a84ab165a2cdc291847919f62a4c2b0411997d619b408c8847096e155c60482eb05e220ea08cc11918122d5433684ca88bf) (q (ReplayFast.packedGroup 6 0x145c15591be8a2f09448e344cb8996460428b91768997132c8c545c38b8645fc28b91748b87132c8c445bd8b7a45f428b91728b7b132c8c34315862a1714883431589464452189c3130b8a4412189c4a322250c3e18785c522010c3e251910e86130c24187825f20450c3e2e490308613171c81f4307860e0c2412f90208613172481743078b8e40f217bc2f7060e097c80f43078b9240b217bc5c720750b9e17382f704be407217bc5c920550b9e2e3903884bb097417386011fd10b9e2e58ff685630c5415886011fcd0ac62e58ff4854b0c4c15286011fc90a962e58ff2853b0c3c14e86011fc50a762e58ff0852b0a54184824b1de60bda14ac20b1e41095612a830705ce0ac4777425584163c7a117c2a50b8608bc14e8255052a17321a1cb7706850a8e15181508aef174421981cf0cce15da200c9cd13a6270c200843a894f16f4253407980f2339a22fc1dd015e117a099c1e9032205640994687858e051411d468583ba1a6434a45a3908e168a045c1dd0122022a20bcbeb082d16ae5aa8b07088115ce0f4848d027604ca240c84b0b5511fe0ee80af01150ff60ee86db0ae504fe139813f090211fa1d1c1d90aed054e67381530745056e0f4818f02b604ca004c00907f904b6372812c81eb03d467443fb890e0fea215c00908550e5e16483968d071c846c987268b0b0ad46a082b88b0333bc2c28d710b0111962328cec803b2da400e40d983d60362340c58519dd15f62be8cee8b0f161c6774409881233aa33fc001130119f60f88c228cf707cc6514679800a26f22fdca3f19d107d60fa85fa8cef07ac36c4675958233aa339cabd19d502d63608ce1016902ce3608ce101650c7e000831e8ce32afc675466980061a1232ec1ef16b9196e5248ce88c8b2904674463f948633a225ec4bd19d918f60f48132880f101c675440b881633aa206c40d19d518ee0ee808a8c73076401c435f800a0d7a262c4c519d912ee25d8cec8983130467644bf897e33b2261c4c319d905de0f681768ad707c42b5463783d21e2a133c26719cd09a61348ce684cb09946734311800e0c42135c26b19cd0ec61d88ce88c6b07d466643b9877233a21d7c3af19d118ce6288cee8c633154677462f80123342316cc4d19dd18ae62b8cee8c53314c6774627989e33ba2bfc57f19dd18360ee869485a7002430642a98fa22fac402424b85a6092c7688ec70ed23b22125c2a90c4e0aa4744824b1d4a3a3415285c3045e0a7412a85cd052a386c6868e1c8c4f3a7c7518e89049518960fc862385da0afa310d0c1007e430a30fc92d0d521c8a22ec45d164210fa2a7c6510a9d18767a7884f1ea1186e24981ca8bc700242f1860c8c3307644e2866b0c7909be423826e8c2f0d542ad884b03a51856600861397ba37145ea45cd8b9a38ba027c04f233d1846027919c85530aa475e422f845e396a2e1c5c31cd5183e5fa8bdc8c1708142d84609847234dc11e4607a2f2300c8bd43c5a0d60f1483645b183ba0f7c2d84605a1822ba4861460392a2197c42146019fbe0bc47ee45ff9f663e5c7c745fda0d62954836454d8a9a304467445f38bd60afa2f8c4411aca10ea2f0cced065e16a425e45db95ca2b8467d437d94e629dc1be8cee8baf33b41978597097917562248467088905fe2a5817f0a21174e4e88649141d17463eb87dd039d0bc61788ce68b9f0b3415a441d83120ad21dacc0107310ab60a38302854310745748cea84570ed467442278fd61fb40e7421d83b218f210ac7e70fc2073a0fbd06b07aa41b2005c2150b9e07dc10e82471df6089c0058e8905423a4c15680f71d4d002e15680f704563aac760800b1db1173e1058f24842b3cec79c85cf1e4e08522e7c2471dee0be418582db84163c8a123c2db0b9e0aa4760824704563ab22e7ced505523aec7598ed31d9234bc76342a9848e3aa4744824b84463a3a123c22305423a52111c2a90b9e1744123824b0b9a088a2e8c22f1cb9173e2e18e6c8b9b38b43378e2a8b973fac0038fec8b93409400290268b8f40cc2e3903306ee40d22e3cce9138e40d22e2d0fb16aa43f228bd16f17da45c2027cced009e466c28b9198809f013c67742aba37607d48de4251a38600248e2422b85423a6412885c3045639d2150c2ab0b8a08bc15045c58b8639c2131c26319cd170e73386c11cd117067638ec90efa1ddc0e945b7a0ca41e483d906b20da417c6b590548b63025404545af83d607422d5c64b1011168e3d3883e8b432cbc5948cfa8b3732945f48bd68b1b2fdc5f28bda8b072f746e38bd68af34534279914e8aef1b74322863c8ae72a0434e86948ae31ecc36082628ad31b6c36e81ce8acf33a460483990ace26842b24567886628fa2b2c399039d158641e855b0236074a2aecab919d5156e41c816d107915666738157074515066778c4d1b9e3152136c26d19cd14f60ee853d011a022a29ec05300ae08da299cbd71b5a2f7a28bc59b19d913d62c18cee89d325443a944e199de32145af8c4c899f1d5c09884cd8ec6074a25bc46d087d12ae0fd81fd0395129e4d28adc8903346411d447f84e604fc11e446f841e066c2f782ed0565117e0fe808a886727544ed81ce885333b428e84910979103e27484eb03a10fc66748b5507710f9e5318a6d03a504c63ab81310ea50f6615a82bf1ab224921ebcabb19d5) (ReplayFast.packedGroup 6 0x18e2433c5450a21218e49d865102a112a65f584a890bf065442ec2f30aad21663288beb0ba205c242bc329108521566748c090cda17ea3e2ca11035a283a3cac7d10f291e860e782150f421f12421c33d063d20ee0d48b828edb162c2c4476b8eda1dac67d4835990a2072418c3cb03a120b62dd85888f2b211c3ca82611b122022415c243047120a62898cf88f830bac3e047bf908e074a09acad30f7e2b7409a81d2904f212441e4825a28e1c343d28255a2b2456c26891392281088e04d880a81ef088c07b82549047412482f41df9e9e077c7a8481f8f72200a40ec35702420e3c4cd86b503a51f1612787c490331e9c5c581751081205657386b515b1204e8979140901f30cc6188bd68f6b1ed4402480d85b60c2a405c14504691ffe2cc85888ffb2dac3f94331a1820cc486147f597d62f5a3f9c9870cfd08461ba836f0395083e107821103951fc61018205039518fe674863f1b7a0d1a3f7c6610c7d12165f584848fbb426485047cba00e131c80447c9a00e262c80444e589ce13923e3cadd026a2b4a168c2d1058a33e23c6c78d0c6d18a63148dd90c6515ae31b81ce83cb07942b547c5839e1e3c31b47c3a172433a3e0c19505650cfe19f831e8f7f33a44cb8add0366196a238c2ed08e11ef6674838703a6265c32d47bb88a610f23dccbe517d233ea3dbc5d117ad0aa615487b59b3e200a3d8d1310f5f45148ac47ab88da10ea3d4c2a103a11e9635e86b904421afc16d80db06151e7e603862e89cb139467c42f585ea33e23cecbeb0fa230045ec479b8882359c21e47999f023e5a3cbc64f17d628446dd8a1281eb19b407a479386ae074c4cb8adc8f170acc69f82b88f13193c508811b10051e1e3ae8d990ead1256675834506ae1a9c24a47858c9a1d8c392478386ae074c4c486748eb31d8435a87588f0333bc103877f8b3a15fa0bfc51d02fd183635d860c8efb14e4288477796621944354893b0e3d1dc632f883d022e1d5a3b7c2c505c60ae23afcceb03a60d5c35386748b5b16b467647518ec21a8c391426784ce34e4134474f839e1cec10e474984261aba3a3c92b0f9a24923a2c89b0e621cac1a5473d8c8e087239dc7e30fbe073a0c2c18503951cde17582be8e6717ec31f81a50ac11cc63ec87d5039d1cae324821c8e33123424581ca8e2b1a943b087228e231bdc59186a50ec224c439146ad839612ac099461b8d5a1a1217ec4910c350ba617482fd19f11c3e67681450a5a0cbc2f08d75097508661098ce6842f086410b81ca8d8f0ca418f415982b218f20ebc1d703b60742359c09b08111abe17582cd02f60afa355c6ef0c191a868a885bc8d3344ac8a14697a25644f2187d11d21e20c3a34ad0c721b51a4e84e90b68d234274858468fa0e2421a346c25f20b51a2e822905a8b97411483045c78b96171a344cfa91f7918067d48fc28bf33df47c945f79efa3e622e6cf2d1e8d01b60368f408b933cb47a045c58a6e454c359913a8a6f145c359913e8a2f14dc28b86af223d14de2e2912c8a2f145c18786ab21e5145e26586a121b9132e23d8699219111ee186869721650c361868695213d0c36173869321110b9e14e860120e50a7612f85c920b9097e12f829d05ce0c34807425f84be411a14ec305053a1a447ea430585be1a3c7df42df84161a347d5420b84161a2c7ca420b84161a247bf420b841617347b6420b83de0c147ab41ef80da0b7c7a1409383ba004c18d809280db0abc1058f2e8073003c00681d900da0d9c01c40b7965a07bc05b447596aa11d2213ca910d36077444386bb0a6d017e23d805e825f17e409743178bee109a148c5f70521052e2fb814a8447088c363425584463adc12a85171d9d0abe11182af062e3ae2027c4cb009d1b0e26586c28d7b1af4361470da296457a385d14922bd1c268a5915c8e0b45248ae4701a24a44da37fd12522691bf687383148df742fc86a46f9a17a4352375d0bf21a51b9e85e90d28dc7424c85546d9a0ce41f236bd06920f91b56834907e8da70c24828425d9f920972368cfcb04b91b3e7cf8fb48d9b3e847db46cb9eea3e22005c00b1ec51b260058f608d8f3adc15742238d8e088c74846c79d1a3a92128d1b304a10c2e8d8825085f346cc8db42dba36246da123c2471e950a561238f488017091c0058f4c84970a5479842478d8e0b6c18582f90496091c77c46c7852a3cda362c2951e6509468da82508443469c110404fa32e013a361d195009d18468c986108d7f464430844cba2da132a35ed16b0995170e8b485c28d73459c2e145bda2ca16f235bd1630b791ace89485c58d5e446a18ad0f906290c4e87b8312894743d425185c52205128e25191108d5f1aac35790ef0b8a43fa357c4a322191aae86c86a1a18a1a668578697a1361a568428693a0de180682c85c984be410a184d01506110c1e809830685ef404417b45c7a01a0b9a12fc30d0b8e1724805825f203517262e490288b8f171c81b425d9fb60972158cfd905610a967eb82a48b973f4c14e430d8d220c342e58fd10c023f822e5c5cb1fdd1a467dd868f9f4e1a367c8868b9ef61a267b485cd9ea60c1679f82df84163caa157cecd04a9082e28b820b060a0b7c7768ecb055d082e1058f1c8a2f3ad418bce8d1d4108be70e822e8557386c1174251862e094415591c084a309448e44317862e)))) (q (q (ReplayFast.packedGroup 6 0x56a32bc04303b218e40e7865710e51bfe4b78cee862b0c5438042f7862a1bfa152c2a505ed0a5614a8f5c91bb091c7af470191ba1c02251c8dd22650c2625190c721c10c1e18387c90612414a470c307209d237e183904c8947128c46f4313a1ca0c4a2a6c4130a99235e0738b6b11c112a66008b5f0951233e36f88d690af17bc16481950e6d1ff61b783db10ad1ace67585a90d6500266038008899f03ac26747f3937e1fca3a4c9cb0ff91aae2f58748893b21fc34f86aa81270034049437186e21272437c9d1119d1bc654486f08c33192430c467189f224120d6c67119d505860d68ceb0366058443745cd8d8a17324d5c9e113be073a4d4cc850c55267e5f587c48a4b14a42928cf8933b220431349958a72151c4bf484399de17a42bf449d893a210a4c9d0e3062526463368838931f2d945af857e931b30042ad498b94ea1aec1c7498383262606037863892ff0b2c1608cf892fb2fac4bdc651141d25e63e281d292ef29cc677497596be33ba467c665119d0876332821c92e720ec0e9486b99d221ac42a497199de17ac27a46298c5233ba435c99f10d525be2bf863b12bd20b6109882c92db081c4b5c2c90471257e24b849903951bf637e86fe879f0f3c4af8cf88847108c3028cea80af014c02b823892d3432c4b3c8df21be128a133c02b0046339c1c680ad04cd01ce1338ce680d701ac03a823880bb0174039823880f300ac0118ce705da01e23dfc7231b0a1c92188c84b0f7d078e0f183108847430421190c292bf41ac4af906c879f41b483583cf12cb17f46744963a0d635ac83643d3879e0f4c67c495f94aa0f4c67446958d2a0c3a066c9cf019925763f58b6317a9256e3f08c0116c62f72141cbff050525660c181870395255e600821517a90dde1bb89c719d1253e32889411001018611a8061047525367cb8fac91631944458494b8b52026c11f47b18d7223743d848a9a2b21ae22dbc5b7115106fe0ed81be80132584004438d84e60e322c4c3dd0b3a16224a3cbf9180e176a4a2ccef0b7607fc2c04829950a2a240e747cf8a3220a230cc7cf0c3124d659286510e4101168a6914f0af20112482c4f703a22e74482492f91ba44c2084c109020e08d248ecd5d0819246635281d292232e346d18b86921f24b4354871e8a9b05e41db854d134e2e0a484c88118ca3162483c13d0469241600181d29207268c33f490185ae08d247fc13d097923ee4e684a891f32fac5f048f7981e0a32479cce90bfa41d2478c45307c21e6a378c6f10c19209e4a488268efb144c3be44cd8ec2133203dc23500f608e23abc66d0ead1d1e4a8874688fb33bc2cb847c91db33b428d85e091d70cac25d48e98b3220b2473c3330f751f6637987d90cce1caa472c59d0811238e5968b3719f5238626387b70cfd19ce67581610ce52096676860710491e9630387a48a6f22543e5822f0f920aac29b46fd912a1bf2187c7cb112a0c3a350c6070d411ade30386b68a2f0aac3e58895045e1f2428b91428947225425146c585561b122e3c7c90b8d097e15587c9045e097c83042f78f920bda16fc2ab045e0b7c7e143078f920c1a369c7c90da50a56155829484970aac12542478556091a186c22f0f920aac18690b0853b0aac3e4822f05391a3611782ab0f921a32105c2ab045e082a23dc22f0f920aac23d42e7845e0aac3e482e7210d01b611782ab00d90c16155822f060907be155822f03dd0abe155822f055d03de155822f01ed1b2e00586ca8d7b181c35e404f8c0e013a361c6070d85170e30385c28d73181c35c47018f961c0237fc7cb0dfd0c4e44a8312862b2254874831491bf1f2c89048dd8f96448a372c6e50dd2073a46dcb370c69131e4c584c719d523660ae863c91af24b446448d599da0744207832d097d234e0c781930395234667681d1081e0cac25f421d8dba1f9c10e48cf8dba1f9c39e48cd833606740e548cb83023ec2267c0ed0cbe133a287c50f22c123264a887e512491fce4d087f28ce319cc6dd8670918f29fc54081ce918b33a43368c0f0bf5230e7d1828b1f4923062fa8cbb0b090da61b4836d039522fe1648584917b060c2e748b99d921da476348b78bde0c7245ac19511670bac15d48b192762002456c2ed05710f0611782ab03de18740c543bf877e0f0467c48ab96822c7a32cc31906760ee2320c6590c820872111c5a9044522a682b8ce920f241ec453c3c520be22868209048913b41d483b83c520821a2a449c2210d7e036c4494897844e2f523dbc9bf138a073a0ddcbeb0f6d06e60dc81bb1715224616485eb0b091b264e18bda80170aac36488971e7a077c448800a912f0a5400541df83be3c9a3e5d11716ca4462155cee9028e3baa117c22f0caa0aaa3e4c7c90f9633aa44ad0ed167243aa449d1b904a1224612582468f071e0c675488f8c92174c0d68a10911b0624445c5430a2122261c383e70825220e0d281b315b5019603280190c7121ee0ca819717ad1bd637a8665043921e64c189950cfd20ee41d8b8a888f114c22348778de21bd40e7479f99661e7a154c84b0fa20aa21a0c31f10860d046748c090bf5010e021863890eb040408b875490e71e4440047858ec619343c28d910e4121c63b2876719f505866c9816090df06cc0d6867290db074c33084ce90d733a4604866d042a1cca031c01900c6) (q (ReplayFast.packedGroup 6 0x33e2265c5ad09790c3e5648a7315750aae52e8824845f295c74488cb11ba0c3c3e4822f0556132c86d43c191963a241e045c594ba1e9229bc8cb1d12295c46e85368b7b295c4658e8911ba181c15587cb112a1f2411785c50b79145e52b88cb1d12237428b468f94ae1a3a12fc8cb1d12237412f42df9d12232c16f46e394ae1b8a259ca5709650c3652b8e8911962374186468d9d12232c346420b9d12232c105447b94ae232c74488dd08f501b6744806c860b3a24465830483df3a240f740f79d1203da0c5c8cb03151b2e46586ca8017232c0058f751f15088652e822081b7297406d4aed94ae422a574c8cb1ee12b7e4658f6e95bb295c8474abb959232ec0a2850309f62aec27d8503157d2aee5af8c850c5616b425e49d793ae2aea567cbd3179e2492565cce9169e199c2fd4ac999de140c27d8abe958f26945c6458799de161c6a8857e9587324c4e94ac18dbe1334394463d88da10ea09dc13b0c792afe0a28599097921565a78854957b053c31e4abb9646330c37688aa90db330c376892485cf1b7c5a7875910d90a764658a571d120a743478a9905cd224e52e86c311252ae60c08f8c826319b4098873295672d7c30a4ab18cda302441e46018c020a92557c89916da26c2555c13d14412aa632781d2954f05145104a99a0aa258c82b4a5da342324c8d14a57a102295c8408a772105295e67583e1210517fe7ce85fe94832fac14f428b8e46361c393428785160a1c0e8495799d6262452e48cb9eca08247b3483b99ce3e3c7cd88ca903733bc2cb83dd0afd19fe22b843c88fb33bc2f383dd08f918fe6778a570af913062628d3709810a361c68608834f455485a812ba282432c5204123824633ac5398a828247048c0d38c01107605a40958a5b150631045468956825733bc09541a7851a17bc0d3428d99de04aa0d3c28d16aa21bc0d3428d83622a6454a812313360a3431f8445089e2ce43288beb141918fe5498a82834f069c4cd8add085a05a4600883a851b0ddc1b9863f19d2303c1468169039e10b433f48119022206c41d4123834e048a552c92f22892a6654c8cef025512d65f584b49547330c550c7e50c29063649c8934830b06340c2423d827e08f2091c99b02452a6e34485c695332a644cd891095332a1c0d381a902412a5e3488694847b0e340e8809904792a560d281b512212a3e7bc81811f022532545c2ed0f1506de2cc823a834f069c0db89109507266c48881b702412a0652d8bda94fb063c0c9835894f311b421f479f96921e7a536c13d026529ae5928b39088929a67448eb3117207ba533c38d04d90abe74482ae8363068c0d8891094c719b45a78a4a94bf237c8314a5d99d62cc4354855c8c7f0dcc6748c0f06ee19ac31f42018b2e123c23e8d510b0d04ae4cd891119ce04ac6768599091e06dc100412b933624440db8c01107605a4090812b14b61f446008bdb17d50806100812118960fb42f3857e87ff33b423284bf0f9e0ffc04241238256048c56b4a5b939627440e74a59813e08d252bcd7909e929560a18236855f22e41574a5197ba37245ed4a4f869628dc6734a498bd626ca43ac7eb0c6d0ed65c48dc11715066632f83b506aa073c35d8874832306440cc8358948f119c226843e893733bc24d8944948b0b1c103841c936b112c4da43a999da074419683a894870a947d68fc09483259c8974a3f947e18b22b9c1f905790f5e67586a907ad05760ae8572854b237415245c791ba171a158c8dd05611b4646e86d084bb237412e429d91ba0a72346c8dd0d190b9e46e82e687af33ac63283d6947f36cc3154a3d8dc22c9458f4a3b96be2ffc5ef4a39963a10f2412c4a3104a449c8974a3785d60aca51ac35d0505164e2c981f48e6f0b1c39b4a3397da1f143284a2f9662194438f4a2d99de319453986328b6f41942db4a2b828a0b1c3f88095046928a66778cbf150e18b2513c6df125a2492512c0e701c619b44df4a2399da050c27584c2944316a411a4a1f8f4e2144420455b8cda25442ad45958b2a07d250ed157224e1a5a4f7d14d229e2e7c4f74a11a0d641b40fb8830901320246c48806941703b407887828f2720543c946638cc6212c41e4a09940a0ab248cc91919d5281e139823a80fb01f4262491992320d1203cc0ad00f1281613b827119f1280e00b801106b127fe0cb811493f31ac43424887910a221c0e743e7a0d60f9c83649f599d2154403883ae92db09d404b896c936333bc549862c8ef326c46c287148ee71dcc3bc80b891bb3f3c4a08fcc848f237412389f31e89091e1238f5c93e73d3c7a88d471e7927be8a68671229d27a6374873c93cb0f743dd49e3858e062431249e1822e074a042c235010a08da4efcd4904650ce619c831e93bb33bc18d877e8233046467749d98dde1bcc0e749d395a6372c56a405d83a20e3404c805780ba01ac02b80d893930b3415b453f85e219b441e42b78a7e0ada4e3c46d0422094a4dfc21510711cde0fc8736937b1b7c4924391951a0e42210caed084126ee5a28b55087d26e604d8234936f0d5c0e9899b15b90e8e07083a2936b115467c49b385920ad24bcc13912f126c635287610e4926be8aa85c2935b08ec68c823c874717441d146cd8d9a3e6c7c7496f964229ec58f41398e4204e438f4905859221ce10382be8e03084c456415b827a) (ReplayFast.packedGroup 6 0x2d1455f4b7f8d6a19da545c1f915152dce1ac898e901716644054b6d858e33bc10985eb036e2db25b8ca5b0a0e073a5b6c78b056a09140c1818706b22d425b5c95f0b0d2d76573867496b7062c2fb4b5986c612da282c0ef0a092bb617682130f1520e63328838945b329462f862a937f221c51640cb997227345a280ca927b17ac49e46b78d721adc3e4485599d210cc42a49ab96461b844d5493d84262a2a46dc6bb0ac5215667489a510a9188e83b8aec8b232564311452b994a2f9c49e88da85c314ac2c8845b05c207d2344c2970c25171e34485c68b5f45348a780b909f213dc2d741a9933206a45c649a192b20ad22b3c9bf1342159a5a8ccef042617ac31f46898c221a224d0cce9042a2684462471f972621c2086c10d0e3d258e1b18ce88ce32e7c33848f395da258c479459fa0be2d02273cced0b3e139c25f4b4d99ce06047d641a9836a06a25a5cfc505612d262f68207056916562ec84550b2906de0a281b6968f3d6456f4b41a0ea2bb2568cfad15a12cf685090b495a3417c7e082a5209113d65ed8daf17bd09966a4826484532b448a7421f843e08a427a4b3b83163e0a59bc1f90d0d18460c585f881b7184406d49d5a096417a2b2c2150ac926fe4ea84330f5a26fa599c5f915352c9e85a8b11a0ea2bb485043cba0d60f2c836489d913a2bb2449c92f231e224a586d0b512d12c267e082a4811b023431d4893a28a456435c8892960f07e42cf82770d0d165616c859495fb257c3ff497399da16640a2852d12be12f2182c3050b8d1ebe40c89728b8b1c1449787af0b892b4627b84f903a12b2e5af8cbb0f7f1f6c3df478f8f1e1e8c43a41e383c62012312c2c90c4923fe676859911fd2afe59089cd163d26766368c6b19f526160e7849d8d761272347c73f0e862c1a346c68d053a1a3c484c3c52081232e55f8cec90d7116c0fa462f96be32ec64289088b1f16cc2c786808a7f1a2c3474507930e240a282c0e906ae1ad413e450396aa117227dcae7035913266778c651339126e12981ac887310cc5654201930a19ca0a0ccef07ba0802040c2b301020ad2091c1230dbe0502187c9530c5d0506282843919de081c281814107da15fc2cc8cec8283048c21c8cef040e142428285570a060c3c2d6868106ba050424d8ce6861f1414281843919de081c27d84c90a0a140c21c8cef040e048c3bf86dd0db6142418784a109f61f4414b8c010a0e2cc46778ced0b321a0425e835d028e2a0c29f41418dba1b6c1788c01052e21ac3e88a830c2e2b9c40a81210e86268c0a0856890d70bac673453f8902246221cc1230dbe048c28485050aae0bc446585450fa2150c6748c0119ce0bb429f884b108e367421c475599d219b46ce8b4f0eaa1b6c43547558d6a1d5221cc54319d219b46008a73169e1e4c3aa8ad10871232e46581f919cd232e465850502461b7c3e08ce691971414284812318022d7c3e886db0dbe1b7446582b305e229cc6428a830c2e2054573874302ce05040e7447b88f6181434a41239662048a056c0ad03a1265e63a862a903f134c40f48f985da0aca408c8110621232e0fc8ce6916b192c3b1868290cf296c25447bf938623e2091c12303f2339a283caf70981132e3288beb02e1048e09185090a0a250449882b48247141c27d8503061e232c3e881230996051c1d5412398021efc5af84fb0a061414284830f09822bdc64287d114e618a4091862b19762ed44d98af303a61a9451744c1898233b2283c30f0fa2141c5f58af28a0f141c43388b48f272d3c3c948b58f7e29cc2a18ce9061e1f4428184fb180219b45a78997116a132c0a383aa932f33b428184fb0b5212f40a383aa916b33a448c899702c21912433c30f0a8633a442387d1180219b441f816b0755141e3df8a730a0613ec28385090a0a30045af88670a9633a46428113134a2e340b788b49197142428288cb128224c415a4af196aa2d1421d461784de074c32f86169197140c27d830f0fa233b42cc84bd028e0eaa45acce9169e205467489a5169e26dc33084388f7f2cc42848cef15fa24ec49882071492250428282bb0a061dfc60088b5161a0fb467387d105e233bc3df809f1196166467648cb96121a023dfc26f19de1efc46584cd06ae0d144cd8af102412c36282850319de081c2bf859919d92c261228238960f0d5c1c74b0393360482580c4cd0d0513266778ced0b3213243404afd861e1f442818cef09f633b42cc84bd028e0eaa57dca950cf12bde3d38b9f07692bce425864b10052bc61ae85ad0d01295e79e8a56821b04343914aef88d2112c21f430f861e33b252bc06d14ad2b2659c8b23087d2aee17182be916b22d46734a5d83f222d23e4c04f0c221f2252bc18b0c39227682b8ce92096417c44e4a1d96a618ba4ebca6f13ad06a60d4834685cf254417342879f460a1c7d2475d899a133c32f8d990eb926ae4d588dd968a2c7a465c8950e4a03f4087883c912b03fc08b883c8eff33bc1ee877e861f0c3c44a415782ae05da44ac1f919cd20960a284ca861f0c3c2848505058e0ad23a4ca7313461d223b6c5b30ed90d065a7834085870b0c17182ba901b1a3434747cb972a2e6c67d434799d20d1c6c6865a8e7b199c39e44c9899213123e4c22101b620323d2d1392282287235fc6bf01b5162e677858b0b661a02303c58b0b22))) (q (q (ReplayFast.packedGroup 6 0x1f12099c1470265078e4c3890283232d9c67685d30b3217645e78bc71216339c2a58373032214445f587db0a8207fc218858f0b720d6428381d9148e283c3e782d50207152c1b981910a2214643be859902fe15040ff84310b1e16e41ac806f0c72291c3298a0505d21f3c11c82ad0206078a2eccb670b0e339a2e9cced07da25322bbc93116010d261b9834880af0e3402b81d08a8307ec53644ab839612ac536438596621944258435d926226f21a4c7db19ce0d746158cef14e617645b28c27190a150444d88990ba624c42a586df116a17bc22c838506ba339c6138c2b19da33bc53985d916ca121c6428541032a17bc22c86df126222d426381d900de18e41a586531206268c0b38bb7177e0d241ab4385870a26942bb43858e92296c1c2866f0e890e161c284cb184605e22ecc5d319da357c2a58c2c8aef17642bb4c2d832a17bc2884c2b86ba32ec6774c2980d205e2613c59519cd30865978c2092df1bdc5a2896e823f2b841ab864f023d25be066896e964f259c59390ca8ba72cc41ae84c719de29cc65d8beb0ba613843a4834a9843329c62f8634983f2cc4612423999f2281416a8238975709ec1df4a7b892a0d5c5d54a0f87da12744c281e906b201bc32b498586a226123d5c289050a0742289c15503a9047e08f880281170834045444586e61eaa1aec5e7088a144c676894d0b320fb424786df126222d4263854b06e606440bf85110fb62fb46af8a2f166219442a784cb141a035426681a5024208641ae8680929b166424785e7040e15fa356cab7212d144e222854b129a0dcc2f38ced091e16640bf8a0f07d60fa41f681910a222fac3ed84b919ce07fc08c86ad0b7207640378639148e194c289892b093a20043c88b70941f33b42cc848f0bce1114103857e80af025c02b41e183c205da4a6ca6f180521a67c0894d16111e362e6861d168d1c461c48902815717a4434408f811e02ac1d8430384e60c0a32ec7a30f191116222848f19d91116676865d1262111437688b50e2229ec2f3837302fe321460f8b45136d1116222848f19d911162f383730a9611141f583e907da06445078510888b33b432e893106e6179c36f88b5190a29cc0bf8c1f06ae20740908b551336111461081d2941f33b432e8ce712621b7c45a8bed0fb6179c1b984c702fe357c25c86ad166219443a484cb190a20740ec854f141e0d2c39c8ace984b19445f58a5b141d308e5aa881c98432ce43bc4c1f8fb624c4265430382860c0a434c19505e6241232ec59519cd045e434811f022e046c2ed865c8a27146428984b9140a0c0a5b3c5ed197633ba3f9cb670fe530767d682b08d13274411386888e771cec335437f86fe0e6c21e491f923e248c5ea4c1b8c9a1d8c390490f8dd2243a60cc9410e41305e3268720982b41e43714c13889a11a42204c11942207ac1f34c0786c619fa48cc599040e15fa435c86b1231167e6749057078a167a42dc35710b6176a435c9890ce5209628e882487af2cc41eb45a58b4a21aa17cc2f904a1301656c8dbd15ad21b6496886c9807330c37b8abe93d316b4632858681eb33a45a780f4918b33a44d28b4f118919ae33589e889f71a9c27d475d81d61d72189d0cb06252fe61758572925324a4391483992a220e25fbc8e120c52fce86683128ad71cec2b54be7990a0d7427e4b5d8d4a2d72562c6a515ce2b125efc13903a52b1e82b8ce920962eb482f9041078a2d022adcc85158d0b6e16d830a85cf156c173485190a2214c67d4bd3a08214fa487cb310c8e243a5e5c77f1af613f25e2c0f70b912f0683c8aae977b0f74227843c97770fa41f589a089fb0f7427e48b382f622ca5d9c59d013608e233dcb9b0cf52ec68208bac969b3de47c085f716992ebe85d90ce8cbb168432e4bad8b962d0431185fd20ae1a2a4a2c4890b3225125d5cd950ce92ba65738ada95bf03bc0748918825704ac8aa4a4983a60d5c33b402196460082515c015001a28aa3c7cb6310fa1e3a39ec9c50dba1cf2368c2071491056e246820302b50c1e368830684bb097418346d38da21b4a56ec25d0da50be611082f885b7088416d46e395ba1b8a565cadd214d2abe56e90a4852b0a545744247848e2ba2158cfc70561293e7ad8ade937f26fc67741a9835233a2443c209149d1e8644387a0945b28b46774a3997fe2b2a2c7c58f19dd28ce5578cee941703cc50549e38bea28e246bc51b1465215e2f789e2874703741d145d981ca235a2cac1f910ad0b862ec82e08a5f14bc2ca479f92c21e7a3fec48b0ff91f664e287d88293051c0a44ba981c6037c14b4b71852e2dc2455cb2111552e9e1068091046911fe048847e94cb093411f4a3588ce281243ac3dd08a61e6a3e5c7cb229d02be05789c688bf299432e41738f460ed40b98874866f16642bf431f866e0c7a054c09508bd0236054808c8e6f0ed45c68c930ae10aae8c782aa88b305ec39b426d84d209b43d98a34845308a48a6430f99160c3a010c45900422b225d2cfad0c0102be05785b082271eb408942aba176433c4c983150556259c86590ad21692e8e0e98ba3046d1d76076875c974700141c642df87ba0a02152c2df054917ce10982ed0be52e863d687ae972f28546e28a0c972b16645c9c95f0afd15ce1638572887333a44d28438971f428c85690b49703114c199879a957f) (ReplayFast.packedGroup 6 0x7e41bd8e9f0782082c5d690a121761bec3288beb085a02fc67685a922c217bc30e8a91042a435c1d58af3006e051c3109127219e1bf44c9892f0f823cf414e86932196259c897914704aa1c3413d8c0907f6289417882b30a1e140429184b1097909ee7bc818111723a7c14e91270b52435c674905706e617543cd843b0a4611442358151215a027c3488237010a1a5413a827704f601143e786990bba455489c84288ae7250449882b88ac30cfc013450d812a20ac2d844cf8d8205f2258c4c7096110a62e185bd0f9102de5758b3f016d0dee8b085ef0a1a26ca10ec08317d62a345488215116219440e78a5b04390d068b0837b06520d02088ccbb119d020e8b08ce70bde062416382b722c204446748373151a10a443785ef1522093c2168ad5042a37444a886df01062d5427584cf0ac21504676456198022e82214ca8722c204446748a9315850b9e67685a919da0ca4214411199ce044442b916082273024089411199ce45843368b4f05ce2b340be811105e206242b942e7969e19b44e18c0915aa2a34548821519ce45845318a4d05ce06242b082f10ae515860be86b50ac12b568b085ef19ce11620bfc48f02fd11865f5865108c12a9e3978ad493f7250452e49f78ba22fac45846f381e21bca272c451089213924efc9fb070e27dc09c47a9828a16a44ef8aa6846709d4119475ba186108c3d446f3899a074c35a875a89d3199437984e88f7717bc3dd4ac794e633ac5439161152622da562c325081106960d181a5142522c63c888b0958717bc56145dd99da121c272846483eb17740fa450da2c2143428787ba8a83121c2f783730a812b0e1b9863c9573026411b4233813208ca0f3cd871425076e0ed81e6887333a45ff843894d729ac39247218ca224fc3904a6d99d616741ee840894cf29bc601423b83fe281411d444388da110a49ac93517b128c65b2848f17fe1b22514ca6719cd283e4d38a31075d270665d88c88feb1f6c3fa413f83f20b1c09f49bd83f2063c09e815893730b242ce8207137126c6103859d00f526062f68cb90afd009e5b18c01004d0f2e56c83cb15ad1e16592878491f7303c53143018faa0c02186cc0116be23ea117c30d0d2a08bc30290988d431a5c350496fa19a259a4a9c13906210f1e1e38a0484f7284413d83ce929b250c4a985da8ad71eb42b5442999da051421443ef87de33ba208c5ed082224d66ea8bd686cf072c1b388d313012476675891d081524ce02980590815240e1bb89cd04a524065aa8b450881055e0e8838d02ad23766778599091215fa46bcb31158922ae57f8870911b03b43268ac08f971f2c8a64179812205e2441cb31025912ae17e84aa90631a941a444a9997612a2412c00d0636025431d47bf911e074a3a4ccef19722a1c270472b841222042e7471d99d2270c5ff85a481972c9454380ca8dcb33bc6428a2883cf079c401462b841e28da300c9a51585169667489a5169e17ea2bbc3dd13610a9616481f91159082e7bc8ce71f1e0604599418b855e1b147a28b470b92062c5a68f7904160a9455c86008a83147444644eb96aa11b43ac4431919a1892003c373000d0fbe2dd83ee86932cc4328871c85bb050c27584be8473093c3df4191938222aa003c191000e0b745b282390dbe24c4328868319de29cc642862d19de226c44c87db16be2fac5168a5b0c562f8462d8bf517fa21c216ec00719de064436f823905ba226c6428a73126222d46768349145e1a941748cef190a29cc5af874910b2209431542dd99de29cc27042398b2a339a02bc30300ad078e28c85dd05ba16920bcc145120104ce3288802800f001c498817919da123c2a585e70fb605fc0ca851117da146c3288b3109960fd40968163183e296c4c389890f121b945ef410387aa20c2003c903000e06540bc820919da123c2a585e70fb60fac1f4817f0a222fb4081892b10fa21fc673837d03b219240e581331001040e676854b091e06542f385110a322fb43be800707d20fac3ed83ed02f208242cc8ce70a82072c0ec8a4703c6040c218858b1a2a16e411c41e39132226c624888714b6078a003c179000e21fc43e87db14b60df437986650e550df61a88b70800f001c676817903220df2003cced0b3206540bc8209091e06442a585e70fb61df4288857f08762fb428c8c391896226444d8c4908ce11ac6738a5b0f8a1db42bb8be10472001c5fa8bfd013e026c2ed81ac8c6f29bc46e437d8b32082424785e70afe226444d896e80fb01f425e430196d218da0bccced091e06442a585e70fb605fc0ca851102f2146c59889310ca204b45f685e7091e153c1ae82d50e5e1ce410c88d71312339c5e48bbf14b6283401b888306fa0c022f1c46b0b72178a0bcc59519cd02760bc809d075d240e5378c02900b12cc373426999ce07fc2d9827704d10f361c683cd14091f164998c2085eb0b9417a43cb934e0fc20fbcb41158e0f2c0fb828715351d1618888448ca70c444014191832232ec677416b82d620122eccc650929064666181908ba728bc32889350d4a05c440187c513c1047e572811e832332ec0c845778eda1f3a0c8c191091e33b2174c3571606074a0c8c37316ce06442a58ced0a36065428842d58dbe24c40b8857683230dcc5b38beb0fb633b40bf819112621b7c5988651116a1de40b881d3179e)) (q (ReplayFast.packedGroup 6 0x2f9430745178a2e14dc8ab46a18d42036a169c5bf05a525ce015802305920e3404b81f90c11252e677831b0f01059653881648cd7039c216866a8bf7050c1c6894a820b04142fd41398ca204e2479c59f11e62d023b8ca9319dd0a06009800d06660a02345c92d0d522b02218c5e90861188e5a0862315321a2a2d3c8190ee2074a1b3c1cb008e0d9a241cced002a0c9c4b9403399d6025401942d9881a102c59c84c7142907d62d382d908a207d222fc36b0bce1442107c365032a2af20aec20f02ba072a1aec89912a20d720e3c5ef136507166498c850905070e5fa8be317c107060e281c30382071c471845e97bf09e46734bdd86e612da186ccb906192f561f68a730afd2f2e598899e911b14744464bc9a0ae33a436a86d91212237a1e4c3c9078d2f1e32f866894f3115c1b18a7890bf17bc42f4aeb99d211b45754bbf83120ada5ddcf3d0c3a2e1a5d6c83b1695254e4a9880293430b1c4d04a3791a628da5d0cb390f352236247888c94af008c015805c87f3295c2fc43f787f20fdc11a4b95806a0742105c20b08511b5e229843c84cb33bc2bf8b65091e099236ac6d50dae2a6483148fb934a23ea2e4c2af0b912e1e7a28b46970b33bc1ee897089b3252426c4b7f8b520c0a124c249048607525bdc37316e332ec5af8aa0803f133400f4b5d85c60bbc67c4b5783f20b2415c4b4d970e37545c2499f8ca2267a4bcc9cd17d625e2445c36511152cce425866896073e6c7d8413397d604ca580c94912c233ea4bccb250ca2132c3c489788e8b1f343a249919812264257fcf7903020c12394c6a90e512b1e2668ac68deb273c37a462d8c5a33ba563c92d158d01e603c8ce695d733a419e89f48cb732ec6774105820a196a41cc7a710710c8630287dc863f0c8418f465999d20c642a88c290cb12b7e18c833b04552ae63528ab88aa7154c1694a1d99d2415c50886d892ab322c4aa8bfd14392b5e1de83c300b9281e0a18a0695ab19440534a21828e2882566c7db06b90eee59883ba958f1a8c1454ac58f12074a50bcbeb142d222e28d888a8e7b1fb439e4abf9522183255ec51b0a961442378c69b0de1048e28d81230a212006328880086470c8c18f4ab98ec22b9c5bf4aa994e629dc19b4a8f94b612a20dfc04d037d29fe6778b5f07f529ee4a884d3108104de09b8abc91b304f446c4a458bd229121c1c147028a0e0a529cc93190a18fa526c77712761aa46ce8348944b197c42583548bc70bbc2a385e294332aa44d848f194e623c467546a78d4e19da283cb610a0d285e4e68a168d0333bc64986810426339a50bc7db198624d2507c5d1052e2942448c207112127ee3e88b5f18022f724fbcbff08662f6a4e4c187139126c63e883110f69086e3108003085104ee10d813a922f026c4d8490d86d630b23a9c90d122e1d4a3f7cce914a61fba4f0c32d0542101a1f7ccef0b2e12241f746598cb207424d5cc0104dd173e4ac85ce9353234c08a455b97fe156a403c311100d25166428ad2927f0bac673426597fe2f52131c26504c524a607080dd112f2d7c5ff88968c5b32141fd8db30c5923a63b987ca919f262450c48cb8e622002439c2c710e50466649811919cd231e341813913c1223626388ca90d732ec12787f490cb19b4607839885af302c16b442b85f601c40ea42d796ae10aa0f3c1e7142d088e16b822290af018c0e544c999de231c264482b99de10b427048258b522ae23f9cced1446357c16e4337866e33ba3f1c18119cd1f2636f86a516621d8432889310e511da62cc82070d0d1d3e0e786650e9d0a5614a8f4f048e092c7938d451ea104a63b48128833f1f4c0cf453197da14c202ac65500a9045e43281168ad7037c2b547c599d62cc4435478d94f633aa136c34f04d91d6e53789aa8e7707fc474471181d622320fbc1f719d11c365ca8cee8cd7039438846359ae22eea318ca6f157d044644081108c5f24c44fd462781ce27da21cc0dd087117762478b65180212d2180c89906010836106882485bb0b74676419194de06422dbc7e30cd513f627e8cee8b632f2c67745ab96ba33aa27dc4fb19d50f5e1eb8cea861f3034187457d81e22b7a283ca710a0d1586539862e890733bc241857c8a5733bc3188dd10c4d13fe27f8cee8a470ddc507450f97e21f1223fca7f0fe507f60fe847e8a1b318429544cf928a33ba24eca75093912c659c85aa88531d6c86043fb935233ba1dbc5e706d62ef2017c0e101ce33bc642802e875f1d94494437b86de0dd4107836f042225640ae434197d61f4426b4035877200d41d7427b958a33aa11cc4d3008108765bd8ad2841707b4310411399d20edc68983b8810724fc31a403d94e633ac67685a919ce07e454391610bde020c5468a91042a2a4c01e8ac305da02a46748401181215cc1d5811319761cec11c4113828e0bb48b085ef0566140428588cd065212f201ecced043a339c5398ceb1ba22a4c546886f085a00f4105827b128207e48b085ef13862d3c3368113090e0d0421a82b9119a0bc426785b084f733a48b08373128216a40fc85ef086a0ae4285850d119a0ca41b88560841729cc84c8ac72082339c10e81811f1e020c793824b048e3de47c28f9b1f623acc07b878d151e0ac446f8a8d10de00f47dc8b09209216dc557800b0d9e1b4c83286d5096622e45498a8719d6) (ReplayFast.packedGroup 6 0x3ec57485eb19dd03ee67480fb005e001a07dc02f19d2158467780fb0d5624b4017856119de084c59880ff121e187c61587150e6a1cb43c78ced03a60d5c4cd8adb13a629dc52940fb805e2cc407f8777142e2fac3138461005e15846778b310d5221d43e48c2b0d161e0c07d888f14ee301a07ecb25174100be07e802f10662d9c677888109c22a445468227144d03f62f5802e81e3188c850402f805e21fc06e80e301e230e207ccf4503bd03c66738ced01e233ac07c802f19d6109c3bd40f999da165c1ee8bff1386084c4c78beb09e903c6674802f19d6038c06e887f18720f74496869b0de221d45d081510ca1039e48d8915126900be0178ced10fa296c1048ceb110233bc40d85dc818703c4563402f906624b4017892d106633ac07c8ced018603f41ee8597091e039c2c38ce6805f33bc65d8b5f005e089c36f892481cf32ec36f80e702fd03f636f8acf01fa33bc65d8b5f005e05fe113892481fb0dcc36f817f186e21d42318c170f5d030e36b89c30fd6339c67680c30dae270c5ff8ceb01f203f449687510dd20a5c48f47eb99de32ec5af802f112d1d46676859707ba270c5ff89a504261aac529898f02de13d44ef83468daf33b46748ce7018720cc3f58ceb01f220cc49683dd01861e3c414836f06ea085c36f8a5310ea2e843a88c170dad20a61ee86df042621d45298253174213ac60b86d6818733ac2cb83dd0426294c4c780c28fd733bc65d8b5f005e089c51346d783a6266c01340c3905e21bc41b80c3039d03f6496862717d61f6c52d80fd126a32ec6738cef0b2e0f743ed8beb0b0e28c467486d706c61b7c43a8c2e8daf0f7436f86d7186e30ba07ccceb01f222046778ce7041233b43bd881b16ca2a8a07ccb250dda20cc66187eb139a21b407c882885070e3c253857082df26945ff8b8d02de0a0a61cccef197620aa61bc3630bd60b7a61ac2eb057d1fae43e87eb10d905fe1b985e702fd20b61ee8597105930ce1c4865c8bb333ac53985d8985f2e843d74b6b99de165c5b5466797ee229a1add04912b905de333898482c30d5c0e984a706a60582080c17706b503f608080fd10052cee59d8b5a985712741be4c298f1e074a4f9c37313e5257652b8c228e532ffc4ae40ff81fe03f43944c1781fe305a204cceb065e165c2044bfd8f2215aa3abc9510ead2abe5398c5880db3cf47598e9f117201b45fe46039096180a2e3cce71f1e06042e3477b8bce05023b9c77301721dec3e548a79782229c5574869830221a2327c18114850aa632782a8944729bc24a439d865e0e72479c8f317611b965b286e48df7412c82b889d20be428455e90bb0df60bdc30290ce8753288c1d44bcb944a0ba2472c09b11c917662ec8cea958b2f2c5624a3fa09228fa613cbeb15e51ca6496872892f7165c2c340c181822ce44bd46b38d6633aa52ac2550d6d284682585ca81cf03940738854811b081404642bd857a350c15c433983960ccc19c40ad99ce02b4514496594222592371cc1518421b8a308c61d178a1842139c27314a9308e5e08aaf18432a6482f43b18456359c1d8486b94b621aa4a2ca290d82251260fc0050c2d303e36f8778981b192c0a8454b86e6152c61645d3963a2c642e94c0b92a21f3430b42b385e225441594c058d3a0542601c19d00c92ff659d861c968f17a4247851095d733a400b801504222baa4f9c3770fe9195632a8150855f0abc5a38a4f13e617225fcc2f305652b465688b4082ef0d8c1bb88c4829f213c0a7817697eb17bc5744bf196b6290c4fc8bed83022c22359c4530d652f8675988b900d9077e5a381df01ed2efe216862c95d32fac2fa89fa942705ec5fc485b8d6a2ba2428cae510a2216a0d9c1af0366284a1e3c3c707a20e321e6cb4b17910f1e1e383cc975b2d3c4e94b698b92184258fc3e9119a11c2584cf8d0c2102c667c8a0501612b2e6738f8f03023e5c60e40f781ee2d1c52789f31789276e50a8bba8fab1b2c4ed425d8bee1f54366883b04b92abe83d8aae957b41ec56546e3a0f61b8a470d07915951b5647086d494af238483248df91be1b5251fc8df20c90ac67d782b093f33ebc5844295852a3e1248ec2951f0d002e14a800a848f091c7c247d5848e3e1a2fbc24700150f061e085f68bf30f042fc45cd87823e0a157c2af0b991b1615786c481ef03dc2e640df81be039c0718c010ac90b6648e82d886bb1f541ae415d92b205724f0c3651579250e4f08cea8e9f27643a743cb980a0f2a2b5c0e70ad5249e3e68943124e24922a9cb690aa523660148a5683f707ec46c413b893204ea340cc850d0123c654388f08e77122439d466b94ea27e2070c0e10cd5120e51f8cee83831dec0e040118022120a4aaccb512a9141e4e585068873037c21c462781c6189a2dbc9c50b6d20a65a28829163d2c0e26381228d172cc423086510d152b061a9849493b71b344ed4a71859a2efa12ecb4b04b9276e5d6825c9367276c4d94a1581ee1b124d9c6670745231e6738f8f03022c0a27fc5ad0b3213fa432c373142d1f7e3ef895110c9127e163849e8f5f04e4230899f03a502a61ef80a88cc72cc4463420d802608322a9c7ad11ed0e661cc87ad108204043d741858a3a0614288430383fe0c0a09ac105026911ce607866304de074a17fc2ff08e6154a47fc49911fd183e2f588748a6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f12447d12719da42b430286e70f8642d437e899312d21b32445c66d0b461e4a412c275104921fe5f5838490fb0bc42b946f991720a72251c6c309461be2098c13119d121de54b8698907f17742bf47cf99de17ac3e747978d221bf44b486950e1644bc3d28a54883b0b1c20e416b908e05ac41f426599d6270c2d48797198633bc1ee82648f2f33bc675832f05be113c1ee836d00661e5a436c36b05bd21961ee873a806733ac1ef8032841719fc84c87eb0dca42843e18b410c46082a42bccbb09c121462d481f91456268241bcb9f05a120ce67789c3083217b42ee86f0905f17ac30747eba15a19fc85a86ab0dc91f3e67782070b52127c51581870306257c4ee47298d8a2eea367c91d10751abe6748b4f0e510b4e23585e505a507861df86af03c115ae49d8132872f3204004415982b215ac67382eb072d0b4638586cf0c9245348a782db09f20b442de47bf99de2a1c65c8b5f0c591ef643b86308d971924365456b8ad633bc5fa81591a822d5c6734517980212d206dc51701b5069e8ac90a1034e09423d8d1610d711e5e2cb8b928eb706540cb89348def1b9c37b47518b2e125c4c042518b8609423a4c7cf0a951d1e8979159228226bc128c2510fd50f8e08a89a903260f8c5b58cec88232fac4e684108a7714ec616446396f22dbc89c914f08c51bde37e85450e0a1f0c3cb441b8626118a20ac415083633e22b5c1591121086689387b082b308640ac856b093a21f4661875a8ad7056466186f70e8d144e85083d98f7e45348a784f90cfe1bf485a86ab13262a9438587bf0616453c17c8b9f04420b4610d875083af075c28981d08433056467687bd110208642b58a16843320bc41987bd02b206546758ced10ca321437b8881197e24ac3ed8b5f0e9217ac2bb821919ce111c1ec877d0eda178c23382d090671ef451c8ce8905f285c0ac46f98c921be2365c6cb05f120b63758baf0dc920a6893867f0d221bf44b787b08ef7449c67690b50d56264c3bd8aa5225e1c2c4b4830b21860b6c57c87ef844227bc45447eb84420b6a3dfc67f216a1bf435587051326224a3decced19d61ef42468ce68f7b285c0ac47b1a25e1dea264c6e70f861bf426446cf8e161b3a366d12f09461af412a86490d99199e85086668f2f0c2c4c982db0f6208823bdd12719da1af412a86b904420b6c02787738e161afc26891388ea325a435c912f04a91c2689786bc8ccf19fc85a86fd0cce1c144c98649154a1be617c91590d951b9637e89930e0a2a94367c64922b21b3616d86cb8d7216f2184d0cb06111a5e34b91568947128c38446c38946451a35fc92f0e111af649791468d5742ec868467fa1721be2333d0b921a1195e36586ce8bef17dc366400b80161b32324d18d0d7917fe8c686c28b7b463435f430ba31e1af2128d18f0d8508868c786be81b716f414a824b1e8a17245278f810bfe2d2c52f8bc12172433c4c9892f228a3e5c521904920be2d0485090b52196259c897914122b6170c06d800b0d9a1b4c46f84b30dce1bf4385804f04a208848dc425184a217d418545d39616174a2fdc0250bf5190657088508bfb004c47345cd977e33ba0bbc17719d515ae24786e48793239467543c787920f1a290c4871115038e071856a891b1dec677437986f2300a131c26319cd105e47f8cec8783105c1e041f58a4207d20fdc48d03f504ee0c1813a8a8b199c2fe4417855e17320acc15919de32ec44084e116be105c47885ef1541105e0ac8ce9147233ba19cc36906710cde24382178a8a1ba20acc5eb02b1077e4ce876b03bd06a65a7860082b3339c355833717d6105c28381a90fb624ac673849d0c820fac1f4815903d20d6403788d30cad05665f58507125612746768c2b03b219244af82170396232c0a3818f02b1190619b84170352127432087c9082d1906320887d16c62ff2320cbeb0fb624ac615864902e2127452d867f0c811c765ff86c8866f33b419b83770bb90dbe045809114c90cde67386ab0352105c673836f06ea085c5f585071256127419b835903d230ac32488cb028e063c0ac4337882e06a42b08ced19ce0dbc1ba8217066d190628387db185627643208ba08353105c673871d19d9041608281a903a51c766748b4f08721f6c2b0871d17d630ac33081ff0b3228c43c7835717aa129c2c04745909e200a39acc0914c51cb64e1872d03a511a623480448e5b0e1c3cb460f840e237220bc4170c1e33aa20bc72d19d633b46748ce717fe1f6c51c877b082d1cb62fa8ceb10ea2fac65d8daf0bea33b46758ce914621bc4673439d8a5a0e72394c7ef0f790bfe2dc82fe8e2b23a43ba87728de333bc1ee897a8ddb1bb43ed89788dd3146c48646d78f4e1d12320cbeb0c821efa357cbab0631030e36f80ef01851a9e4708c21157917f682a8ce917ee17f207dc5eb01f51a7e10888568d1700b4015896481d703a407583e68c47008c01289648bfb17f45e045c5a0822ec42e58abc8993264c231d18f0b89077e47786a682ff3acc2fc41778d3e29d40d640ff86b21cea07dc489105900be36f8ce701fe17bc07d8cef0ac200ba07dc02f01f6084c283817f02ee1abc313417f805e1dda07fc0fb005e270c0bf85eb01fe0bac0bd887282ff33bc5af8cbb0e5224a426440ff805e03ec5ff89c30c4e2fac3ed8bdb16c205da07dc0fb0bde) (q (ReplayFast.packedGroup 6 0x2b4a20dccef06c60b7a1b6d0b508350866676804d19ce33bc0ff80f504320db44e685dd0efd0db667786f1015212644e3421999da01346738c0119de166467587d117d608642f88a6f139a17745ec868106d917c684b8f791d3e1ca47c086c5048e20ec56585f7060e3e3c7cb8ce7030208647dc8a430daa12cc176865117d61f4430e8ceb16621814676804d09da44e467781ff22c2449c79e90d716da21ac85685c70ae6412c5798a571846132405c86a502a10db667782ed17d61f4459881ff16da2c4c58e857302722bcc26589b6843319445f587d119d62cc4302909719da01346738c011d3e1b147bc82470e5220ec2fb8f8115960c1c7c78f9719de07fc0c0859922c203d44988a17025a0e0c85685b7179212cc1768219174a0a7c1638873046a060c0c3809f06b228bc4c78401123d086682b90d7212e33ac67684ed2272449c5fb88a7043213248a6914f173a13e45cf8c111682417c824904106da0b522dbcbeb0fa216dc14b871c89db13b4677452f94b60d0227bc55f0cf112de3e88939109204ca143cbc1114e1a2c311828714850fe682b8544829f29cc6008b5f03f20bb454588f905721fa44a084b5156604cc0a78cad0622316c418877509a501367bc8e9f0e523e046738f8f03023e5c0268a431f721f9465d8ab287ef0d645bd863c853f3cf4454422f9d3e0fe2026c30d009a18747bc8e9f0e523e04362824710762b2c2fb83070daa339c0c08f8f22c2449c67680f51e7a435c242905717ee11a414f80f51ef23a7c3948f810d8a091c41d8acb0bee0c1c36a848520ae2fdc23490d719ce01340ff8ced0fa218740c08f8f22c2449c79e860514e608bc2688865215a425c37388a70dfa1f0c4c986bf07ee1f4465d8ab287ef3ee4387886b0b8e3c9c44e90a1216a2d7c6008ab312d212d4618912f029e1b0c12a8eb30d6e22e48aa868d10ed0a7e675909910ca0f74453913916be300425a8a4106ee3ee4435863d0b8e42b4759889d0cfe22e485086fd216a1aac4c98aa50e160a7c1bb8ceb05bd0a7e820829f227207fc6768599224e0b1c09f88d912ca14fc348896f225e09548a086b722aa1a5c8a6869515ee086a14fcf270d1a1a444b7912f04aa450435b91550d2e45348a7869515ee13e410d422f94e6181407a8f791d3e1ca47c086c5048e20ec56585f7060e1b54242905717ee11a45f590d719ce01340ff8ced0b321f4430e81811f1e449c79e913916be32146008ab3096a0a7c6568ca518623ee443585c7215a412c44e86e70d4e1bf43e18993154a1c2c0a78eb311722a0c117912f12d242d485090a3212e1a3479382c707ed08be45c8c01096a44e430e8ce703023e3c8b0912719da03d47bc8f3d1d3e09548a086b722aa1a5c8a6914f0e2a2bdc27c8c11045e19444f389ed11ae12dc05c422fa08208bc7938145058e1a1c0308279157227ba25bc311178d053e1bb865117d61f4454582ed08da094c2b98af302e21f12026c30d01ea3de474f87291f021b14123883b159617dc18386d5090a415c5fb84690ca22fac1ae8fb90c3a339c0c08f8f22c2449c6768f3d21ae21ac2e3904b113a1a9c297861d1ef2171c24290570ca22fac3e88ce703023e3c67680f51e7a3a7c02684f72142428c84b85f11e4e053c8208363089e12dc75988b90d1913de67684d121ae4584447404d8c0a1bac86b848520ae339c0fc861d03023e3c8b0912719da03d47bc8f3d1d3e44e45af8c01096a0ddc36690a12146425c2d4876920820f1422790ad096e1f0c75986e5117220348a6914f1e4e13dc27c8145058e08f456b804c8ed333b486b91270a7e188c07585af0dca42b43e146cd980244e489390d70c0a1bac37e916119da2ebc4168993229a2a9457b82d1215a42d2297cceb213242843b484d116be300425a83770fde4104227852f215a12dc793867f216a3acc37e86ab11721a344c986910d991fbe67381f90fa2187467680f51ef23cf43f7853f029e1a2c3118145058e08f23f7d161224e435c67684d10d261aac4c990ad0cfe224a3b4d0d7224e33b489c8b5f18021fac8a6914f15ee13e410d86eb0dfa1fbc85690b4829f3c9c67381f903023e3c29f868b0c460e3437c82ed0ed202bc2b98965081e04f40a788028df33a7c37c404d809a0e7237cceb30df1128e37589690dfa128a3f7c6ab1326449c67691390fde1faa435ce9f0b9217045458f268fdf45345528af705a11da667382ed03f200a401580791a7602b2387c2c703f21cec31a45f1858e07e41fb4403980226944e1871d13fa298a1fbc1450f520fdc201879a8b833a7c5f0452f8a5e33b22c8c66f0ac914be2d4870e853b170414e4219a24e33b467590970a8a428433f90b50dfa1aac4c98219154a25a438590c12186108c1858b050fde0b6a234cc150dc60f14450435d92a232ec566889b06ba21bc43543f99d6622e41fc436d99da0db484b84cf227233bc0ff90d70b32449c0a280110a5e0b1c3b48a0700c21644138896507d62f045a885f1099216e4234436d99de2ef41ee80a906da2daa158cc1d17da0ac2454cf270c3a2da244bc69d157d07ee2f7819d0aad066e0cd81fa894744bc25148938d221bf4366c96f0d991e5e89c912719da42b4302867f0f2d05ae3e8866d18122cc43288beb13861de40b5838711261d8c5994893870e233c0e947c586ae) (ReplayFast.packedGroup 6 0x1ca441d8ced009a33ac01c8cef0b32123c103884315521a041178fb916961f54302861d215a44e484b91271f023cf43e883eb07d223346738f8f01b600e40268ced215a33ac30290971d3e1b147bc82470e5220ec07a8cef0b32123c103884315521a041178fb916961f547c0861d1e7a0fac1f488cd0a36117c0408cef1489020679385c917e21b5425986e7078a0dcc3be91391172449c6738f8f0b8e06042c581a720963acc4ae825f0f862d0417b90a1216a0c4c552870b04a2151c1b986e1056e02044ca89b504ad094627e8691061244bc12a914104a2013c8aa40db83022db40d3886b1f2e41045218f271d66171c5f588df20920d6c37c8bb109661bac3e190a30d260bdc1898aa50e16036c86b86e10c6210d42e9425788ce10fa117c7e512a228944d587c905d1069e1f58b1e82d727bc37b40dba0823a7c2e49139224e33b47bc8f8f0b8e2ec406d90a10c4603ac85a85af12d21d1a06dd139224e172c06d9139224e33b474f85cb1682428485a8969225e450412a825122aa1a5c8a78695173e2e7414e869081b72d048a681a6807303d4676804d19d600e42a080db19ce0dcc5f58651040e16640cd80ff033a01943e884350a3e132c6138383013e1a945d14137931213da06dcceb01b62c8c3708cb9139a18da06dcced01ea00e4026854109a2449c5f58651190a33ac53990d719ce07e430e80f50a0e21bc06d87d10ca22cc41b9846d05da15cc57984cb05460ba206dc0db1f7224c4441854c81b7425c7bc8e9f0e523e04362824710762b2c2fb830719ce06047c78f97053e2e9436a84b319d6181485686e70dfa3c9c79e88b91d660c14825895d0f86264c35f8c0101ea097c47990a1216a25a489786c322b217fc16d85bd0b86455434c86950d221a3427e90570db626943368bad0e82159201ccb5f0071019e4a08a58809f2cc43bc8651229a453c05c8b9b10961d8c32f88b50eba1c84334893912c2095a01cc0cb0fa233b4893913921ae33ac302804d19ce05ac85681811ef23a7c3948f811f1e3e5c01c822f174a1b14123883b1596425c07a8a73190a2a0c0338fb91536412c4ae87c313262a94759861d11723cf40fc841d1e4e097c47990a1216a25a489782550bee0c1c36a84b30dce1bf438583730ca230045f5813720ae1a3434886950f4a170c02782db0d4245348a784f915ee304406d9041065607ac57386a50d6a0c6428f850907950cae188861710fa200a033c37300cd05ae06590d701ea01341b9865119d62cc474f86c51ef2091c394883b0bee3e0456583071f1e3e5c67381f9030222e46428a730c0a44e430e9097224e33b479e87d118022fac0338fb9083a21ac5218f270b8e1b5482584b312ba1bac37e816b06e60bb4236857305462a0c329416b9d66097c47990a1175e264c552870b026e415c0b5868d20821a4c4b4912f228209542ff82db0b7a170c8aa8697229a453c23d84f915ee30420b5cfb921ae449c67683c5101a2e3c4b4912f228209542ff82db0b7a170c34b8695215a1a4209bc5070aa615a40b5406798021f4436f895100ce2a0c30b84eb1591019e60087d112a2303c5418616807333ac07a8ac314060fac46684711586280c1f588cd09422f7459c82070b3232143e686df0b6e123c1b98ac314060fac466877d0aea11b45ee8207190a146c22a844b0246117c19583930a8e339c03c8039140a0bb41fb826b026e1ecc0e888f700cd16de3288a2f02722fac04f8383046a0b1c4018af302e20c4406a899b131216da238c47119cd16de2af8afa8a9b32ec547889909c1019e1b28067078615322bcd139224e33b48aa86970b5e1a5431183c317a61a4227ecf2711723acc07a8f791e7a3a7c346816b20ad100e437837c87f3453441b914e877f316c4cb42ab846e18244a08382847744e486084230c0a1f743bd421985960efa026cce703023de474f87291f023e3c7cb8219045e2e94362824710762b2c11d8fb91536412c676804d1d660fe4155909912ba17dc18386d514ae1b8c85688b91802458407a8f3d0de21f3c5b28f27106618743e88beb20ae22743468a5121421a4c34890d70d562fcc41442ab9d3e1b147bc8247107617dc18386d52096295c3718fb9215a22e4600818122c203d479e86050dce1bc43e78b651e4e20cc30e87d117d6415c44e868d0556412c52b86a70b8a100c44e42ab94a2428c86b82aa847733b40268cef0b32339c0ff83f9215a08644378f791d3e1ca47c086c5048e20ec56585f7060e06047c78f97045e2e9436a84ed180244e48b0912701ea1f944a886df09fa1bc45f383dd0eba16e42d98b6510322a8c31090d70b6e4264259841b0f364104228844906b613248a68579095a25fc11d45b792a22cc4607846390320e641a882e887f308644378f791d3e1ca47c086c5048e20ec56585f7060e339c0c08f8f1f2e08bc5d286d511723acc676804d180233bc2cc9161224e3cf467590970c0a141c25990ad0dce118c676804d19ce086467590ad1ef23a7c3948f810d8a091c41d8acb0bee0c1c0c08f8f1f2e08bc5d286d5212e12cc598860509da44e48b0912712a21b7c533875d21ae19444988c0f025a02e42db83f90991118e7dc8b6d15363c9c825861d0fa22fac12f895d11e61f0c85082f7216a0aac18990d7139a2d145378a51141e177423186bb0d02))) (q (q (ReplayFast.packedGroup 6 0x2cc45f58651005600a401185a900ba02bc4a08c050ba104ae89390ad0dce1bf489c87c313262a94385905719d233b40fb8a9b214242d44b48797225e14fc8a0825520d603ac2bc86b6815f00ac01480230b52209402e8147129d02066768beb001e00ac014802319d616a467381f9104a01740a387d1129d003e0048cbb001e284c673400f8012003c5398b310ca2321467381f905d61f442b984cb02660544352884b05d1003e0048cbb001e458467381f90f81003e74f86c51ef2095c8208ce919763ee456e82471e4e20ec5a58bc9213212cc675905714be32e486b88b9001e02040958f8e8103339c0c081f901020f0475980ae81034264856913920ae33a48938ced050e290c33f90490102417c10590a0825733a45f58b5f02560ddc1b987d118022f6a095d12719da00246748cb921ae3a7c3628f7904ae410465d8fb915ba091c79382af10762d2c5e49099096642b482b8a5f1f023e5c143867f0dfa339c175820719d60f742d48651117244e401e85d51d6617e40fb90a1216a1aac4c98aa50e16230407e843b0fa215cc16582c108d605442658045013e456413986b7043604aa007ce9f0d8a3de412b904119da00246748cbb1f722b741238f2710762d2c5e490990966415c52f8cb921ae42b445c9139224e080c0c78bf91d660f04143867f04520024676800f0026257c4de8ce68453020485081f70bf23e340c08a432092417c105cb410c4603ac114820a83ef415c4fc882303ed02068569139216a1aac04042ed97d6132c562418d8e2a06343e542e78326155a0b1c7db12620fd4598865117d6058c0968a5b12690aee49886ed04a505ae521816a827304cc5988beb0ca204e43318ac50abe2ee45e18a5b006e0ed2158cf7905610836677831b041a1c32158cb5b0561083e2f4820e83ff449c676822908521322052cced03a202944754113841207fc27040a599d20c640e880a502250ace2fa885c8557065417e89e0841f123c10742a394fa18f214ec193031e21ec1ac840084ef29cc1fd425f8ec6212c5e34257848e17da128d139224e33b42a28512845f190441e406193de02e4030894118350386415889b0696296c070415d932625a4552912f0e1609543654065858e33b40a281f90b521ff40cd8a2b11b226b41bd815d04e20f1c032823d081e0cec19684bb06be149c20a41f38bd633ba0cdc5a90ffa28ac4ac404da0921f0c82f899316822cf42514009801201342f58cee810b1f44208404d809a00242fa8ab30fa101362f78008807344e48938ced2182430c211860515f227bc84c86668013002401c8251009a03d40048543007233b4243822f06e62fac2a087fd0ca216a43e884b719ce07e40cd825305ce2d54233846b02660e0c1cb884d03e6067428088cd0666119404a879b010a1392128ccef040e16c20f9c38303f216a43be85110a32281415589ad013e07cc4bf422f807200240658ced19de0f7430741f5889e00ca0c5c4bf010a131c1e98a0c829b19442a78c19057502c6263809f156a102a040d12713262a9437e8ced0dca0b4407789ee801300e40268ced001233bc103847c80130024673403d88da094a004c30d19da0134004849116ca07e407a83730072094c5aa8c85016200f454983df150623346008435056608ba01ec1811d3e1b147bc82470e5220ec79e803903f203d4676804d0012124c05785c11f020dcc129846708d618745ad8c1d0bee0c1c45c8eb301623c9c0c586d516aa435c45b80fd0f364104228904914ae1b8c0fa803d0a1610d201ec651215a0134676848f16ca44e401c85a9224e054404f80810ca2321401e8c010fa22fac61384cb15060cac35a84e281030534040423ba096295c37180810b3e2ec2117c651190a1f4425b8397184e132c0998617109a1ad456c84e315ea095a0a6d14d008a12b404240b1892207e42d48a2b03120b1c09f885105fa300415988d90dbe1f341bc81d109d6307a004c30d01ea013401c822f053a02c432881f906e633b45f5814d17d619440fc837319da16a4642825104be33b41b98253190a0944058865117d608ec5aa800908d6119c25b87d118022d7c0fc84cb184e04cc426827715260f7c54188cd06221df415a86b512fe138c0f9427799da0e0c1b9825308d6119c2d480fd0f36054406a8451013e059c155856904ee28143d683ff09e60ed20a6c2a31282053417342a390de32145f587d118022d7c07a804d06e600e4265813304a60bb45aa8a931506133415142ed990a194407e8139065620441cc842d15050b9e0fc85a904bd05362d48a0710de32146008b5f06520f6c18f833f00ba009c5c18911000610b43d38a8302420eb426681d3029a2d5453542a386220a7e35a8562853b02a423789c684bf10d42b988cd012a182c12182aa83e707cc12bc8e302a10946000832907b60cfc0138568847733b4476831d05020e0c1ed88cd086908be07a804d007202c436f818483eb3a7c30e80f508da22e47938f3d1d66062c820904917622bfc7c740818d4e02020c2c93107ea270425481631136296a058c1f906e633b42d48145145614740c482c70d0e0b9c0fa8185097a1df43d482710a8e0fcc058830d0ba9069e89c91270d4e19fc26486fd0475036e2368252810319fc37287eb06421f0a01ccced007202042768ce681033a7c3628f79048e) (ReplayFast.packedGroup 6 0x7c6758207041e16641ee898f041903b6674800f19da002400f820f17d627ea00fc11b19da081c00f86df121603b4163880b013e28ba076c11b003e242c6d78cb5195601860048b310ca22fac230854f02660b5408f87670eca266c4c480310cf206f44388c7b102e2d3200fc0090bda007c0bd849e803f3c9c74f8f791172002467485ed003e003c1b180eb1d660f0408d8ced0226181485683c520ae1b141238fb90faa1b64103841b212e12cc86b883b1696083c8b085992272449c59885070ca22fac0308d9d0db617442c28941129e05444188147013e08dc673818104ea05aa030c11b1e4e3a7c7bc88b9001233a42f6801f001e0d8c0758eb3078233b40898605215a0f1482b86c5048e3ee43ea86d90836425c25990d710762d2c10791612272449c0308f8d0302290c2a2804f099101867938e9f1ef222e40048ce90bda007c007836301d63acc1e08fb900c217e44fc406182362cc43bc8ced19d2003c2f68113003e181485683c520ae3a7c3628f79048e3ee43ea86d9040e106c84b84b321ae20ec5a58009041e45842cc9139224e151426480b900c222d42bf894107d60fa44698b4881d70a8c42e401f823618148568b1716261b84591877919da0024674800f0bda32cc65483c520ae3a7c3628f79048e3ee479387d50db220ec5a5820f22c2081c08988b92272449c00f85070309007e84b84b319ce060407586e116461de4103885d003e063c0c980f301da0d6409c40eb9d6607040c680eb017107060e08f2711723de474f8a9b0bf23e3a0e0c3c114862fdc2a2889d0df61f0c850836c8273294c174401f8ca20bcc42e8573032e132c00f4061a29a12b4030411b99da0024674800f022633ac2f6820708360cbc1b1844f07ba00cc58584090ea21c34469809f1306128432a41179ef22fc430e411399da0024674800f0bda16646188c3b188630fc65c8cad194a32ec1b182070272044c0e08d9d11820b7c4a08ce702361f4421d89e317422d542be8beb06920dfc4a784cb02660e5404f814705d2047c11b84bb022e09e433d41c180122cc467382eb17d6194410387d11506254c2b941398bda32e41b18ceb05bd046e50183eb1351044e10382c7118103ae57081c0801f03ac67785eb001d019e36f8b5f16623214539850712aa138408983bf145a13fc0f5889911360d2c52d86470386019a075cbf5001f003c0fc8ce6815b07e4673400f8012003c22c8ce6801f02b436f800919d2003c49880eb000e058c46440eb99da33a40078139015a1f6c5f58cef19d611f45f38935139627441bb8cef07ba2fac498865107ea118436f82bb01fa2d542a780a71836133408e80d513362a9c56640ad801204e405681f71d3e1b147bc825720823ee456e800f19da002409c8cef0b3222e482b82471e4e2fac41d8b4b1792297c07580090f82339a075d16101d60f04759885d044e063c0c98b7281d733bc28390ad0ca207fc86b860516623ee482082291b3a1b6c2e88585128205444188859026603ac84b8be7153e2ad408d82e8845342b40ff90d70a0e18145988fb919de1de40758185212d046e08d8b96830b2f9c59887790ca216144a08151116a1a7454f818481d712cc0754227853a2172075d13920ae33a48938ced050e0f6426490a113de02e446180eb15a107fe370863083ef3a7c3628f7904ae41047dc8add001e33b40048ce9027222e482b824719d642643e7847d10363c9c8b08b6517d604ac41d8eb316960f045e48a5f050e12cc10681ff214207dc2fc8f8e841b2d144e6820d150a28f2106cb45139a28f454481ba83ff44e48938ced21ae42b41ec406790e21c94033868283d71b7c3f682270696225a0c2c85905d104e6004813908b2339a09cc1390dbe06120a0c9310dbe306c3d74139801e2fac4fd8ce700121f02095c85d08da240c43d402988a2164a007c00f00520b1c6778207001205ec2f68c3519cd02b61638cef040e22cc673408193960eea014c0290012003c67785ed0a0e020432886df121624842308883027102060409161179e065401584a0810300240078cef0bda081c01490ad20823a7c3628f7904ae091c41d86d32272415c7dc8b4b1792297c0408cef0bda081c2838b310ca22f9c2c2894102a200ac34e86a5153e2ad45e68859172e04cc08d82e88103425c259808112821612040c5070c0a2cc43288cef0bda33b42cc912702a200ac04f869d0d4a2c645e6885907ce435c1d58bc1028e132411b89ef04ea339a015cb310ca2054434e86a50ba20bb2014cced001e33bc1038ceb005211f48b04029a15a42646758ced001233a40078cef0bda2fac8208e9f0d8a3de412b82471e4e0abc41d86d31f02194410385992272415c67382eb02822e1440d83dd0fa203f42b98497093202bc1d58151028e027c11b8273049a28744b28acb0c1608342598a5f146e234c10880631782285c86b81fe801f17d40048cbb001e284c673400f801e07ac676800901022cc42838ce703f2082c84b802922c22f3c5e8862f05d900a60048ce705d607e40408a731662415c8208ce919763ee474f86c51ef2091c79382af10762d2c52f825715ba2f247c08beb001e230c21181eb005600a40118cb921ae32946568c85117212cc7c78f97050e04ac2fc8eb300e20acc23680ad032e15cc0e482ed0996148c08f81208417)) (q (ReplayFast.packedGroup 6 0x3c0ad8ceb0ffa16a4033800d06ea064c4c182530aae0154233846b05d60b9402d801b025e02cc094803d13f6121c3a4406797d633ac19981cb0fe203f40ee860b0a7a16144998147098e253c3eb8c2480c333bc10381f30b61013e0fc80ae807b0264144841f01b100ee004803b1426339a01dcbf5007633b467585a9001233a40078551007a08141ef809519ce09cc0e8833b065a0ec4063840a807b33a46768009001e33ac3fe88d30aae0bac673403b97ea33b40048ce9001e33ac0ad87fd00de072c30586c10cde004401d8b5502fa0bc40e68556807733ac676800f0012056c674806f0ffa072c0ee866f007a00ec5f589030746093c299403d801200f41758ce6807b33b4007800919d633a43fe85f50022032c2a885a9007a013c02f82050b0a0b2c04a846b17d6155c0cb894f028e08dc03084df07620f1c673406199da16a446a827319cd017e00485f511a6155c1758ce6809f33a45f5865102b633ac3fe85a90aa2094c481806706ea08440f6802d02860ccc3f880950c1608dc07e879b0b0a09cc142897d0892250405a87d1098e02f43c4840b062e00fc212403d8bea00ec8b0800919d233b482b90411d3e22e40088eb31f7200e4824905f21321b147bc824710762d2c2a28651001e056c67587fd04ae2b745e484b30cde01bc19981cb0fe203f40ee80950c161614360894102a200f45aa817d05e207342ab403d8bea03f406590d719da33ac2d4909909a2449c1298903073e25f483584c701622d0485090ad216a19fc35586fd13261afc01e84890c920b6c2de86b922b21af48978969085209cc673403d97d633b420784bf05ba051c0e8894f0542059c2e8403b801217bc0ca855705d6339a008cceb001e00246768011007633b4007800902b633a467580cb01062fd44e3403b801233a4676800f19d615440ad80710196217c23682f30b52013c3288beb00c2019c01e8b6500760ddc299403b99d22fac5b2812b00be081404a807b053200ea02fcaeb11a600ea01ecced0b52003c16e800f19da16a41d4800919d201c423682f315d6056c2a884c7011e12e40e88155007a0ddc1ba821112fa0ccc3f8809501fa08dc03d807f0532075201ec00f19da16a41d484b9001233a4038846d0aa2023c179804f17d619442078aeb02b6104c01e80cf0bca177c298853500be01544c1833303961fc42218095046e2ce43d5818a802333bc24481f30021020e1ef808c80cf33ac67481d1067602741d8837706ea084408180c70666025416c4061819617d44e380a919cd013e0ad85a919d215440cd8a2b03ae084404e403b8ca22fac674846d05e601c42a889f509ba07543e8884f10060284673401f828e0eaa008c15b05e60b9c4a5400f801233b400f814500760044677800f19ce019c509400f801233b400f8145058e003c296817b037e33a41b18ceb065e16a425d8ce703f2116409f8b3711b208f42ef85e5014a13bc51a403b8012007c0088cef1976284c673401f809e00246748ce7003e00ec0088cef17d627ea027cced001233a40078ce7003e00ec8b0801119de2d7c6428a73145a181474f86c51ef2091c79382af1076095c7c08acb060e2f247c78f9703020f1489c9057224e17d465c8cbb21ae3ee45218bf7182a42b437386fd009e449c676800919d2003c0088cef1972435c00f8e9f0d8a3de41238f27055e20ec12b8f8115960c1c5e48f8f1f2e339c0c08cbb1f72290c8568cad0bea00ec8b081f916be32145398a2d06c622e489c803d1d6617e454d823b0a0e082c25b89ef0f962cfc40a404fa12e15143e189930dca2a948a6914f173a2e7c30e82d1216a428444e85c7029e29a201dc1f90bde001c3e0401f8106435c0088cef001233a467380611d3e1b147bc82471e4e0abc41d8f81159642640078ceb089e3e3c0c088b9190a42b400f8ced0012003c0088cef190a020c6748b5f19ce0bac0fc806119d60cbc22780330bde0654155804f03b21b7c3cd83e1146615dc44d888708c2296c0708879099a28040a6401fa2c2007c3ed8b5f17d62fd43fa803b0f3627441a58576803f33bc5af86c51ef2091c157883b04ae0c1c5e484b31f023e5c82b8ce91f72290c2a2801f113a2fac5fa8a9b025605fa041c011019633ba030cce9002233bc2fa8ceb001e33b40048cb9215a435c197844f00663a7c3628f79048e3c9c157883b04ae3e0456583071792426425983631f1e339c0c088b92272415c89382eb007a32ec7598a691f7217e408b8a9b0a8a227433f90a10dfa42d43558993154a013c8b083f90dc9013e0fd82aa80733de479382af1f0207bc08b401fa24e19fc37e913919da00e485087c3216a0572008c011003e2cc4004865119da081c163880b013e029c5098ce680230024007801f19d633b4296832f082e16640088ce914560d9a00fc5eb01d6013c0048ce9003e001c4aa86df126222d43ed865117d62cc40b1854f08c2018451782d5159a1cbc1ab808313361ce454e8ada81d733a4007811301da106c675404f99d2003c089836321ae03b467680091d3e1b147bc82471e4e20ec00f83c5117244e482b91271f7203ac107841b0faa2d2c759916119d6425c85686d907821814259811b0bf23e340c08a430a8a13245f5850712b615a4027411ba0ae27e4128889d0fc62a6a089c01f03fe33a4007800919da) (ReplayFast.packedGroup 6 0x270c5ff80090bd6081c4c78beb17b627fc6734033800e003c242401b8f8e0eb41c386611495001e007800919da006c003801b001e00cc01a400799de179c01c8b4f134a04644e986b50d762ffc4e1873d06fa0a5c5c1800702d205cc082403999de179c0ca8ce7022900d616b847f1662194449887d90f92143c2a7812d06960e240e787670eca1cc432e8387099a26644c48031070a19e45f788aa80670024012401b99da33ac0198cef07ba006a019c033001e28e2019c009004b17bc67381f90f81008e2f3848f0b0d006e2f3848f0f0100466768527097a130c06284f103a1003e007801119da133c67340118012003c0088ced19d21504673835d142500460078ced004600442438ae88023006c676800f19d20024011848b00221544673803305d60b4a008c023001e137c007800919d2154400d8363004a0fc467382eb0fa215cc0088a73190a00d2011cbf5015a008c0048c8516aa00445398ce705d61f442b980358022132c099884b103900ce1e183bd19ce0bac0fc815f071a28a413585b50066182415f805111a5008e0048ce9001e154400d8ced0dd22ba4011402583f2339a011c009001e004400d8ce9006a269c19d83630046009421f801b001e0e541cd8038804b29cc5a28ce702be07e417589448047008c0128658806b0024007801b19d2154467686e915d233a400d8009001e15441b183b9007633a400d836300222b24004800f0aa20ee41de8035190a29cc67686e1168a1de449f8ce702be07e4169838d145215cc13586c1116a16d41d3803303a60a340f680530cb100ee1c5843e8073135426040338582086200dc00f19d20024676815b0066006c677804d07d60d64108819300c5006e004800f19d233b400d854106ba284c673401b801201540ca835d15d2002402a819522c235040c9819719da003c00880330c46009401190411d3e1b147bc8257048e3c9c157883b0da6287482b8f810c3a006c53482b114be305475988b9224e3ee402780390076339a02ac00919d2004402a800706b9015602a85ef15d101562ab82eb19cd006e019800919d200440348003001e15441798aeb08da006c0ca819311a61fc40ee805515d215ca02ac65117d6020459881510056216435283770a46074c1ab8889026d00ce019800f19da133c6734033801233b4019817b17d619440cb80111662015456a829b054e0b54673809f000a0a3202ac00919d233b400890411d3e1b147bc8257048e00cc0bd8f27055e20ec3698f81032a45846a08193032e003c82b91271f722d2c5e48a5f009e339c7c781811f2e290c2348ae9007707e406590d70c0a19445f5808102b62cc482084d120ae03fc2c28573215a253c265802b02a2274434e86a5023a093c1f3852b0d5a00ea027d05720823a7c3628f79048e3c9c157883b1f722d2c52f82570da62f240048ce919da032c86b801114e63e043288beb0102003c0ad8b3109a217d46738f8f030207e407f8f97148623042b9904908d2253c265802b02a2417c4e886a5023a0f9c5a086a7111e428484b8c85156e18a2019c00900660044674800706b900ce01985ef15d100ce004855705d6339a00dc65117d633a42a88ce702be028421587d10e890046007800919d21544008806900360f0c0278ceb19da0cbc227803311a6056c34f404f99d20cf41b0822a8037006c6778ced001e33ac1ee804d905e33ba00dc01b001e33b4004801119d633a43fe855102b601340cd82a70536234c1fa809514410136328893117d61f6c0ed80690b521a7c1028a2b012a182c1fa8147046e0924673401b99da00240078ceb0022056c67487fd00062fac00d804d032e066c0ca81931a82234c19987f103ba182c360805513a2093c309805916aa2fd40278b7d086d01665fa890280ab0134004801b17d61d6a027c65101fa15cc0a8817101a901366768009001e00440ad8ce919d61ff434f800d17ea18ac673403d86e617bc129401b801233a46768beb0ca2003c67580110196056c3fe8069000616a42a885f5003600f40cb819b0326350446983330fe215cc04a860b01fa1e6c4608151100205c440186c10892051c06a8237009a240c5aa846b086e269c1d883d507a22e5c4bf80d3016101365f5882109ad00f62fa80090aae0bac673401b8bea33b45f5815b0ffa121c1b9854b0a8214041bc8bd1179e094c3be85190aae0ccc3f8846705ea03f4460897d129e131c0a384e68023003c675801119da0cbc2d48009089e00cc00d8099080e01d402c8ce705d607e41a7401b99d20d8c676832f0b5215442078ce705d6057c0fc803d0e3201bc00d81430ab212ec2df85b509b614a40f083b0807b33a41b18ced065e16a42a887f311a2074400d813d00de0ce200dcce915be0742008cced001e33ac0088cef0912081c0f9881a802300446768ceb0b52006c01e8145058e08cc673403d97d61f6c0278ce68037003c6758ce9002200242a8801b19ce0bac22c82d30bbe019200dcced081e16a41fa865117d624c43ed814719ce200c00d88d5090e0d7201dc5450099006e016884f02ad0046675800f00c200240088a1319cd00460658011001233a46768ceb0076003c0ad87fd0036003402f401b97d633ac04c85a90666072c3f8860b0a7a23044998059028e131c0608bcd129d00465fa8009002200ec6748ced17d6)))) (q (q (ReplayFast.packedGroup 6 0x1c0fc8ce6800f001c0078cef0222009a01bc46716b900c61ed8370804f009c002402b8bde1072013c027001e2d7c6774027804e17bc00785f5005333bc55987e10fce1732013c0270ca224ec0078cef0a1a12dc31387d117d61e542b5884d084e21bc52d842d00522cb423c805f090628642668cad0d461ad421088e311ea19da013c41d001e33bc213802598020074297400f801e001401285ed19da00ac65d881b19d6009c07980528057009c676800f004a00145b2848918021e9c1da81751b5e00ac600802f12a22112015c9131081009e002800f0062339c0138ced0056003c0128cbb07ba0fbc2f6863f1926206c5b28005125a030c07e8c1b03a62a540d88b970ca100c667489c317fe030c357402b801e248c0124027801e00940028027001e248c0124027995632d467586a9166224b408683570c3e133405b83af12ae266c4c48031133a298433c400f800a00940158c3f19ce003c6768c3b006e03ec4378c010f4e009c5c14037801e0014012802b188633ac1eb898710de109c3d04027884e268c3d0400f99da003c002802719ce00940158c3b188600dc0078005004a293467583dd0056310c013837317d6194449d8c3b17a22f3c014805f167213344f1805b051500de67486511276109c5268b4f19d603ec4d287c7070e01544e287b7176e2ffc01b842e80b71a8c4d8400f804e339c012802b000a33b4621805b01ea0f742f6800f06e632e42ea405b911a0f5a014cbeb12761e240144027800a00ac0128c3f004e189c2138a5b0a2d009e002802b004a17b4213806302f621bc60087e90f160bc403281cf0f5a2104033806319ce00942f6802b19da00146188c43195a016c07d886f084e30ec2cb878b1a7e18d403281cf004e269c0c3837700c2257c363895880cf135c3fd40659802272c1a0405b82f61fa42868ceb00b61aa4598864d0cbe06b40a8878b126e0bc44a3822e80c700942f6849e80c334fc3058095048608fc0d5405f83660694090403b835e068c090402b805633b4002847d149a33aa015c005149a33ac01589c3004a17b467685dd103500a6328893b133e00a2015cce9004a17b4002802b0c4e33b402f83dd1036177407e803b14b5017e0028a4d19d500ae01285ed000a017c6768061162e2c4c58e8ca91966018c1ee881b0c7e2d943c58c9305e2339c49e82eb0f0a006c6008a830b4e074c3d38b831716268c01588db0429018e0128061163a0014675877680c333b402f905719d245847dc80250bda410474f86c521ae339c49e90ad00c20f7431f879b0f163e3c2dc85b308a2112417582e3048a0f3c0228f3d0e5201b47d186cf04ba3e5c5a586d91486297c824846920be2d040d34061800a33ac526405f99da133c673405b99d62cc42ec405996be05ba02acce9134a2ffc1a3402581ea0092029c507121e24b459886a90e22030c6148984804b00940028a4c804b339c012837319d60f742f3800500a60444676842701961754007862710cd003e2f38189058606242f1837307ba179c1d9848f0efa16cc67c82cf001d014e675802508fa33b2028c9c3147500ee34d8862804b009455987d08053074c3518150804b17ac6758ced10362d9430a87d080372d143ac400f8a3200a2004c7c519d5001600d8cef040e006c0028ced099e339a002c01b19de17ac01d801b19de33b42cc800f136600145b2829700b21602002c025007600e4676801b19ce003c5a789a519de014c1f6800912aa1b7c3ed8bff00aa046463d8051003633bc02983eb000e33b42cc800f001200ec012803907da0154649858109320da44af8b4f134a216c4eb8bff000a03cc4a8866d0dad001657780551926099c67382fb02a62d3c4d2885b17fe0d5c0e9828315b600141da86c10e96074433881b504c609a4039864500c609c417f846d06320724292843f03ca26d2028c05100b603cc3ab87670eca00ac43887b91712163429b88610cfa1e8c50d89f70d3a1aec3a9860c80b700e402a8c7b169e269442d8bff06ae074c56d805b12aa2d3c36f8b9110e21d5a02dc2eb0e6d016635d81a880a31f6c028405582de1e4a029c01b19de33b4012800f169e00ec01c89b3134a16644c78a5302de2074013835080a32fa46558582809f2fac38e403b803633b400380250fb6003c67785eb04c90096007801b001233b4003802519de17ac673803b07d60fa451b403b99ce0bac67785eb0b3225c42bf898f0352125c3608a3704da1614112863a804b33bc2f58ceb004a0f8c673402b899a2e6401540398dbe24c445a4035864e1244091403385d607ea015c71f09990096675832f03e9006e0078a390012003c00d8beb138628ec012401b801e002400d8cbb16ca00ac012401b801e00240038ced1976376400d821700572fac3e8871c80372d3c5f589b31386156c5ff89a5190a05bc012871d0fae10b400d4007800e00ac67684cf19cd00ae015800f147100ae01585ef15d100ae007802b0066002467381f90f8100ce4e18beb147500ae0078dd917d600ac3e8871c805700242fa819519ce0bac2ab4007806633bc2f58009000e003c019802b19ce2cc44e18459028100ae67785eb040e16144e18941058e00ac4c3887e800f33b40078007006633ac01a8cef07ba2ffc2528beb0fb617d45188780806b00cc6778ceb07ba33b42cc800f000e) (q (ReplayFast.packedGroup 6 0x74677815919ce018c018887519d601cc53a80b880e705645f582a9016a00746778ce700c600c443a8ceb06ae33b41098c010fa202841bb84b50bba01cc5a98b3f016233ac6498c7b16ea0d4c02084d9092a21342d040b185d2048427d8b7718d631b411c407399d601cc40e40a1816a05645f582a919ce0074031803119de21d467587d1014202d400e8cef02b2339c031803110ea33ac6768beb0552084c3e88c9318f6322c0398b55167e117424a878d18da0d4c26985dd13d61ed2050c81d05d22d4c59f84fb18d631b4269856a80df449c36a880500dd01ce6458dc118f6324c675835717d630043e8838f1316216c05089890f1a2cbc59484d300821eb45ba8a8080632fac1548cef042630043e8807b14a233b45858b13162e2d9440d803119d5018e05a8beb055201cc00e8cef10ea339c6758ced0426123c2c58aa910ea33ac676848f06e6291c2f18213016233ac676848f0bc60dcc1098c9314a60d4c1f583e9092a140c03140b1903a2d54058843f07d60fa422d80b681732fac3e888b1080502de46680b70efa33e2039cbeb055201cc673801d19de084c23e8cec80e733ac0398a6f16423654282878280c7084c0ac87d1119a0a4c05b8a25103a33b4247877d00c5007605a88f1190a00745f582a9061a21d405c401d990a02d44788beb055202e400e80bd084e296a05ec7bf016a114c3cd83db07be23c45af862d197630046738341119a0b2415b40b999d6319427d82e8816f0b1455d40b599d2270c46240b3923233ba058cceb13d212c424a40a98f9a25445e5403d807a2e842ec40a18622185c02082f10ae1020e793861080f727343ce407397d60aa401ec03d19d501be37e912719da151404140638c0e1a02018c0950061016e5e280a880ab09fc67c404781922e5201ecb21144500ee3e88c01012900c640e8c93038a2b02015d12707ce02e4039402199de1e2c2e7809307ca096c31f400f801e00846738025019612346764021801e1efc01d8cec801f003c673802b19de33ac01285ef000e0dac0fc8c0100621b7c36e86db052e1f4404a8ced0b32133c247806100462aa41f483eb150600844668b03016900c6673802b19de009467585ef000e0dac0fc8c0119da1664247806100462aa41f483eb119a048c26387d100f602541ab82e90ce622ec55c400f808e33bc5af8007004a0dac2f78281084e01bc01886dd04a622dc5aa83db119a003c2908cec8063001c677806f004a17bc6008ced0062015400380250bde33bc0378ced0a360dac140803d028a0bf42f040558fa202543288055152622da02ac93b19de2d7c6428025150618b42668bb500b60a2a023c007004a0eda015cceb19ce07e40128c8518ca29cc2b08b5f005633ac5398c65004a17bc6008ced0fa20254059402b80c618cc05b8bd1113e229445188851572011c2b4802b0142201a023c8a319d615845398c650d52011c01285ef03f21072023c261016100c6003802506ca0a040188054807b00940c48007089e0d94023839d0c720e9401e40b7804a2ed453f40ad804a33ac6778a7318ca321431485610bde339c10487c080771b846758a6f164600942478c010bd21aa449d87d1015a025401d40b5927633ac3548c0d0ebd02ce49d8ce719d61aa405980b10dbe0082058cceb015a02c2059cc0d068902c61ab81ac806b00940ca85ef006618ac0128035000d02b632580ac80170a5400540af800e00941b585150a7502b63b1872681532cec3278b0913f100960128004814f2d0c18740a581d21bca050cceb15c60802047c16119d50216674842d08660282037c01d011d0096673806f18021f4401287bf19da084c2cb8beb010a29441ee898e814305bc09a40258fa2339c0378007089e2fac2028ced004a33bc05086f106ee1772012c4270049028667783dd0bd610f204eccef190a2d7c28389be81331d8414f408f884e2152046ca1101e1020e41187c31326020455289690ee642d40348b1105b6188c11085af00d902066769127010101be5268cea80cf1c243b9806705b601bc2de40818e121dcc03482db044201be036806f09a244e440940218d5224ec040800716561c0c59a80210fa2084c6008c8b14a631ec40f83eb07d225244d48a250d1e209a010c021166a2cac354893b01021b8436d87d115e612045f287910ad22154000816517422b941f58b0113522892010c81d0f262d5467483630041020637086dd0db61f441098c0100fe1e2c04082eb04de28941ab8083011e0232041c07f0fa21e2c1758a25180209bc1ab80830aca1fe40b28151191631ec5958b3509a502363a1808c812b168c6c5826e807733ac3548357068a19d42d680950d0200ea04ac6a9099a074c39188af1571023e53b835117421eb40a887f91081023639f838e810701fc3c582eb107902066748b4f19d219b4600807f0f160bac2b3407f85e225443c5407b927622d203acceb15c600ec339407397821c143e1806913260b6c552806d0441003600685fc80e3276c50a80f880df456c3d8406da2b21ec2034d1610615019e8b0864880cb12cc33f402d805a17ea011c02319dd018e13b8cee80c3321408c405f96a60e5a02ac8cd0a4100c6192803080a72a4c54388b68053215c677402799de2d7c014400f9802321400e87d1085a073c54189a307221f1c3a08616800f) (ReplayFast.packedGroup 6 0x14e4c78401180212d2022c1930e1a23043fa400b80123de42f583dd07d20fac6759097215a18140228959119a234c7938f3d0c3a092c14a800b170e20ec02990410da6015482b8ce71f1e06041528799183a2f2452f880500b2016c6768599060613b44b291391782285c3e190d713260c54010ca1721ae3cf414a8f27049618745c3883b0f32307452f8bc10f86264c8938aa50e1601a4010822100da1f244f7405b99ce002410380790ade25b202cc3e907d6011467385eb054a23345b8405580a60fa41f58045119a234c20c89c30fa62fac60486c907ba33ac2f58ce7054a244c48d89230c3226ac14b866b0e5a0e1c4c481e680a7115c022805307d62d941f487d3119a17ac600805507d20fac02288cd00a62d943e9804e80ab33a45ac8beb14a1014e029859919d9014e2f5868100a629e41f483eb008a234c22b87d300aa33a44d283dd19d60fb45aa834d13a61f1c3a6847280ab10fc1bb88c480a70fa41f58045119a285c16485eb0e02339a022c5eb0c4a339a008c0050012081c1668ceb06ee01140c3818306b2270c6748ced0b3206dc405814502f20b843ff809f012e25640688323139a291c5d0843b16aa11ac40a87830006004402a81d0808b0ddc00286d10012081c03f82cd19d61b7c3ae83570f2604846748ced1016027c083804503a6068c5988674808b006c275843e804f000458a8b0f16362c646428505015203cc4e780270fca0d2c2878c0b124e2fec2ed898b1866033201cc7f1120e072a01ac0f71e7a187402d403399d60ca4359402f84062aaa007cceb08a60f22002c005000f001c01286df0bde339c0fc87c1001d001e0198025005e001c1b58ced001e00d46734033804a001c0198ced066e003a019c00f00be00bc00380250bde0dac6758281089e011467489a5169e33b403085a917fe00cc6758007065e009428d844f091e29b411885d6806733bc5af84270872021467381e914ba00cc2558333045a09ea017c02f19de1584675802f19de2204012800700a600a2017c00f000e0094017833719d900be673806319d6017c6768561005e00e400380250a36123c2f3836b040e06542f98b47015e163c577854912fd00e60228ce917fe0094247806319d6179c4d28059169e12742d280390c8a10cc103878f1552023a02ccb4f00b1018e012800700be179c436405f808a27344624045808a0094003800f041e33b2022cced008a001c012851b0f7e003c2a585ef092602b419a803319cd01160228cef11020094003802900a5016607780a4808b33bc2b08cea8087324c2dd8058807b2d94550401d803a42d201bc54515322f02018cf3d0105009e65b80a680430b6c2fa82f8801300242f585ef0bea009a00ec9d5011a2424588400999ce0074031803107d20fac4ac83dd19d600840ac80150fca03d41668213057e1274600850719da00dc1ac800904260f7467583eb06b2257c09d825906a500260f4800910720df2004c159002a0084031803107ba33ac01e83ed001100de1ba8c0103b21644021403199ce00c46758045002a056460087e5006e1e3c41c8350806f018c0188ceb002a15846768b5101ea00dc2dd81590042084c529804514ea017c5b2848f1542248c0398c6b013a2a846558c010fca2d5423680930732100a04ec43b06ee1772039c0f5006e018c0188ceb002a15846768b5100be01cc21d8499042215b40188ceb002a15846768b5100c6084c00e82cd028a0dba049c95518021f9435a84e90ac630ac3b587ad03722102039c01502b2018c676805f091e03d401b8b651542248c600803119d615845a8856d004200f42dd821314a601146e58ba10fca2d54236807301ea0084275407383a6118c4c481d909d21574360809f0dfd017e0188ceb002a15840598cec808b339c676803119d603d401b8507002a05646008ba100421f940318213007a01143c78839130901164aa8a5319d6158424a8357103a0ba42d68c6d18d62d546cc8b3f0046263c21d837709ea2f8c0ef403d8a0e1f9424e865f06aa037c0878a5b0e9d00de0188ceb14ce0052018cce700c6084c00a80f510ea00741668ced05c2165c4c78aa306e60624247877d088e0afc3b680368043254400acce7003a018c67682e1002a181401890ad1f7203d416681591e7a084c57689c914e21f4445e82b90c6a1dbc31f8eb305e20bbc2dd825b0b6628544ed86cf04ba44e41e78b4b0042024c5b54021a12e449c01085071802324c5378b450f3e141401e8b450332190c37a403d936e1e9c4c68819143e01043328b65052e2ea442989e902ee1ef465485da8043435c3cd8101089a410402288df100a1bf4382806905b608840368aa513261f0c5e08a5f20ae26944c88b4f1386180439a87a70d6a0e1a00ac01d00c600c46738ceb07ba084c4e48ced16d600540104031806200f402f8ce6807b018c07a801d19d601cc673403199ce03d4031801d059a00c40ac821315da1f4415c82f100e633ac632803d0cbe300428380df112a15a43c3405f98ca018c00e82cd01ea05641098a7100e61f4415c82f100be30043d38507131a2acc0208a1f0cca329432081770f4101ce3e88a7110ea32e4559406399ce018c675886f0139018e67780f5003a0b3422988f10f7e1e6c1ed83df12b20adc3958028806315ec31a401d803a056401d401d816a))) (q (q (ReplayFast.packedGroup 6 0x370463d868107da0fac4af81d916ca30044aa803b0fb6166401e837d19561eb40718a7b028e2ca459f823510b60062007c00f2082299c5b886d310ea133c84b801f2272299c86b8b7117d6410460089650fb633b42cc91270c0a0fb4554898f0bba28c452d9057143a1eb407188051f1e01043fb86fd0041007e3e480a8803b33a43ef8854801f115c007881d07da29bc3cd4019813e1e0a008c005001233b467381811ef200047598a15048e000c4ed883b0bd6014c00d800b0fb61664893800d0c0a42b42fb820714ea1aec37780111f1e1e6460e830717ce1a0401d8a25190a425c24483572272262c13e8b4f001e435c82b8bc92082297c402803d0dfa246c342802a8023449c006800b00360004002801d08ae299c86b860500123de47598a15048e000c4ed883b0bee339c0c08f8f0f32307418385eb00a61f6c00c8991179242b42299097100a1bf45f5904120ae1bbc53a8ced0b320c0c4b9896500762dc405484cf0c3644e448d80e7004200f4008401d8006002c00d87db0032180c2f586ef001a29d401d80a9103a186c4dd891b06ee1e7200cc005000617ac029801b0016003437786bb14ea1f6c01d8a2501520d5c30d834312361852001c5eb000a0064482818f03260d641038ced0006077457e8c930036002c3868cbb01ca03741a5801d0dde18342cc800d0592263c0228aaf06ee2ab4578898a800700742f5800500120064482818f03260d6400d800b0fb633b42cc800d040e0b246738a53131e141c0278ce9000616644c787db009e33a4529809101162e9c30486c1049a051c10f8cbb148206ec4f98a5b15e20874180400391a61c344af804504220c8c4e88a5b15e2015c1a5865d0006207200ec5eb000a002400c8905031e064c1ac8ced001a081c1648a730e1a18fc048808b0c120934673401985d6339a007c457007d002e011800b008600140048ced0b32003c10385eb0fa21b4400682c90002115c01f801d00322cc44f3801f139a37144f889ed04be1e6c1f68a0b0b5601640e987070e2602fc46d8a5a8047002c002800919da166400782070bd61f441d082f1001a0b240009041003e00cc01383ed14e6008a013c6511b8a2cc41bb87d11416016438387130eba00e46cc89bb020e04243048147004e09044238a488073371404c88db0f0602fc52d401d8bd6001422b803f19da166410388910fa20e84178800d092e2aa401c400b99ce003c84b8fb900023acc50a800500123de412388910faa20ec5a58049179242b40068605100a006c4378b3120ae010c6769127040e17ac3e88f3d009a3c9c25b861d17d617745e28aa9006a15143e182f700b636645a290d713260074005880f07fa15f41278bd70b3630ec02a80750e2e012a00ec081003a25a202dc00d19da17ac00282071122177455485990fa20e8417880388067010c002800919da166400d82070bd61f4436882c9117a061c0bc81450c6a08444af81090afe00cc21e405980960eac55c80270559007e2cc809f0e2e202c00f8234803b171c00e405597d60d04407894703590136002800919da16642f583a10da2081c164818702f206dc31a824515f9012e18881328093270c00285eb07420bc444887d100022644558816d0cda2d3c0be86b5070e23ea021c0050bd622443e883a105e2000467489c319d230245a78755026100fe5a78963137500e66008681012a289440e403399722aca011c005001233b42cc800f212e3ee47bc80011d662854123889110762d2c3ea801b040e17ac3e883a105e21b44006863f016601346498b65092e44e4600881900323c9c5f58a25009e00d4528833120ae435c856806e803300240bc8958801f003c1ee801b040e17ac4e68c010b3a33b41a0883e801f001422983dd0bd622443e883a105e200044f2887508820ddc6748b550aaa302433686b50e65003600d80050012081c16485eb19d60f742ce89b908a6026c48b800f028e1034263806b01760744011810b0096012400c83f50da2224403b819f0fa606841d5814b0e3605244be803300720ddc4e6800c8047008c002800919d60f7400789b9095e33b2011c00500120b246758917040e16741ee845301361034035800f01760744092812700062ecc06980010bd61dfc2c4802319d6081c2f580cb0efd008e43a844119d2035c23a847705220c5c212803f17be010c147401b8036001400085eb00a61d7436f86d111221f4c512401b800a17ac67680550046006c1ee83e907da0fac67588cd0da2018460080950f920ba200dc0f5000a00241038ced091e17ac3ff8c93016601542cc82c911e2339c02d8ced091e17ac002820719ce1ffc2dd80b311e20dcc649800100aa014c36f801b0dbe33b46738005040e123c2f587ff0b7602cc4788c9300aa014c2758058803710ec00d805880b70e841228bb312d600ec67581071202207202ccc0116be2a0c6054055800a1654673405385e225441d0402784f2339a000c005000233b2011c7e90f9a1b42000c00119cd002e6228c490a6500062cc800b040e17ac029800b0bd61cec0fe82a50c4a16641038189004610c4055819d03c61f4c36f800115fa00cc01380090bd60a9428785b90dbe002c1038619169e154c05181cf085a1ac42538ae3062211cc48988fd129a064440481f118262822013cce9088a009c65f8b210c6d) (ReplayFast.packedGroup 5 0x9c1788003144a182400683c70a72006c01d82e8800f001c00e8cea800f0074002800b19ce0054007837300120b240fc800519d616a45bf809b000e2aac02e837906661eea007c00f000a026c010400f800a0cb4229809b0b521acc4a180250666007c0ec800f0051005e0028ce70b2a0052008c00519ce07e4022400d8022339a005c00d001627345a28a3c80270014009801704060112000c001003100ae0008380803b000400e400d80020032014c0010051009e0008026804b00043b8401f8002007a007c001001d002e000800a8047011c1dc40158002339c01181f90029008e1648024802b010400a8ce7004a1f4401585f500ae2d5c178802508ae3004003803f003325dc5128095008500563e8897519ce30040038025005617d402b8b5705e2005422984b5144a02541bb80270092010a00acce7004a1f4401585f516ae0bbc178876f115a3acc02b90411f72425c0048f791e7a0a544638b4b00e200b451f80371f1e339c0c0865715ba1b54012802b001a435c2fa912719da25d46008007215a18144bb838100ca1f0c37e8993002a00640468a9b0062013401184b5144a025482b8377103a208c4dd8b1108b60f3a016cce71f1e21a2003c001005a33a40038beb007900b6016800700f500b60008025005a33ac22980390f3500b6675800707ba2fac0194021859200ba003c001004a196c1648ced19d617d4003809b005e014c793824b1ef2091c006861d21ae3ee489390990042196c02b81f919cd008679e8021107633a482b804b16962e041ba90ad01b63acc01a8bc50a8a019437e803b19ce07e4016821b0b8e1f0c4ea899300aa014202bc0250bea22fa02acc1104362c9a029cced004a33ac004822303f2339a00ac00100a1001e00a800680a3019c676402f801200ba027c00912e501360048b06809720ec3ea83cc8047270c5f5802280932d54589843e808b23340e340098012001a00ec01d19dd010e41a8cee80832dc4677403d80a233ba01ccbf519dd00ce4fd8cee80572acc677402794e633ba011c4d719dd00862428cee803f059c677401d800229cc014889911362a3a00dc6b515ce0f2a00cd0ad0c0a2c32008ca050c11003e1a58cee801b32e4677400b950e33ba001c7d30f9a0ad2000c0110006002c00e80030bd60014029801b00161f6c512803b002233b42cc800d0002246c007803d0d01003e1ab8c0102ca1a243ce4001800200140048ced0b32339c181801b000600ec2f5805300161f6c512801112e606047bc8eb3142a091c41d800d215a17dc103800f000617ac002800900a6006c00587db144a00446768599001a081c1648a5317ce)) (q (ReplayFast.packedGroup 2 0x5c00a8373000e004c16481f9009e17bc0e382bd000606741788b8119d6009c2858009013e0244008800b0056289400a8c0100761404284800111160d5c5aa8af10936021c04485ad00fa008c2624009801600146738017002a0dcc003800903f2071c16482bd05de17bc0f18a47002606745c08ceb0056) (ReplayFast.packedGroup 0 0x1ea33b4673800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x890008020000040a000a000000000000000084000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x890008020000040a000a000000000000000084000000820000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x890008020000040a000a000000000000000084000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 86, 91, 157, 159, 173, 175, 182, 205, 215, 228, 231, 235] 0x890008020000040a000a000000000000000084000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
