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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x7160e291ae83e707148d641f18f961eb40c541d38912074a0f4c1e90eb107be04e80a3141907b649886df0e4107ae045808d141907a66c5875a83cb24c40f241e7866233b20f2c7db03c1078e6588c7f12aa33420f0c803010a20020d4c075035107763ed8cbb17b906a60d480b683b31b6c34a41d783662b4a0d4c1a9014228320eac6970165074e67785bb034506a603a81a8839f2f6c6ec8bd8839b4534276914e839746642d5919a8393283c6e18a0c838f2bd467d41c5a352031c8d541c39136226405941b3952206ca0e0ccad19a106f65288bef142106ee3a98d9d0ea906e649886df0e3d06de5af810c836b1f445f0407780ee20020d9ca8d016506c65278a5119f506be38f8d9d0e3906b64008da70ffd06ae63b8c8119f5068e67781ff034506a604b80b6834f029405b41a599d229046e18a3e82cb059467541a38b3216120a3c14719d9068649887db033f19445f58800831702f444287910f15054e673815304d906063d6883882fb2b6c6e08ad882ef2d9c5b480b282eb294c52680b682e716ec2be41718b7a339a0b6cae302d905be1f483eb016105960b28abf02db2b9c05b416b9086368c41e416994e229d40594167948a33a20b2cceb1576025c55f415f87be0f6c0584157877a0f0c05a4155a396476a081c103200905460819002829f040c800414b82063ffa0a4c1031ff9033e0678f168283033c78a4135819e3c4a098c0cf1e2104be0678f0e81b7036c784412d81b63c1a095c0db1e0904a606d8f02824f036c78040dd81ba3b9a092c0dd1dc9048e06e8ee282430374770411f81ba3b7a08ec00b1dad046e0748e84823303a4741411781d23a0208ac0e91cfd044e02a8e5e81bf037c727411181be3932070c0e11c8103be0708e3e81a738c407780d31c45043e0778e1e821b3214085c9a5170504263d38840820f211c3ca8806820b405c4d3901882073fe40008ffa81ff29945348cfa81eb2dac5b680b281e7201c6c2880481cb395c72c809f8d56027c67540dd9db602f476e40db9dfa1ecc77f40d59dd234d477540d19e323c6c3e940cf9e16030478640cd9d923b1c6968e9e80af0434759400b80163b0c75980cb0016035c0748ec300ae39d47428e97001603a402a8ec300ae3b147558ead1d3e3a4c74180f31ce1032e6948e8a80af3acc7338d1d1cd1002e07a805701d23a1c06b8e7901ca399406f8e55019e033406880d501b6032c00591d923ae3792005c00b1be5032e0658e0081b7036c70540d581aa3862068c0d11c5103360668e38819f0374723405781d2035c02a80df01c23a6c74e8e8b1d0a39d473b8e691cc2393c72080ff01a6033c7108e231c3a384402b8e0e81ff38c439f8e2c81eb03a406b80551d5e3ac474f80f11d2e3a1473b80f39cbe395c68b8e5881e33a7c6918e8a81df03bc70680b91c1d03be0678e1081d339ec05f8e7c81af01540728e6280ab03a407780d701a6033c7198e351c5a38847118e1d1c22015470740ef81c2390a074c0df1ca1039607280e101ba3912072c0df1ca5038671d80031c79037e72480bb1c95037606680d71c6d033606880cd1c4d034606a80d11c2d035606d80d51c11036e06d80dd23ae47546f140dd801637c206dc0cb1bfd035e06680d31c49033606880cd1c29034606a80d11c0d035606a80d723aa474c6f040d7801637ba06ac0cb1bf9034e06680cf1c25033606880cd1c09034606880d323a647446ef40d3801637b2068c0cb1bf5033e0668e03019e03448e791cd1bb503460058de8819f032c6fb40cd819a033c8e891cf1bb9033e0058dea819b37e4065cce11be9002e66e8de6801300246c1800a819300246c0800a818f00246bf800a818b00246be800a818700246b9800a800f00246ad800a800b00146858006818300146848006817f00146838006800700146828006800300046818002817b000468080028177000467f80028173000467e8002816f338c66f8cf6816b338466e8cf48167337c6718cf2816333746708cf0815f002c66d8008815b002c66c80088157002c66b80088153002c6698008814f308400540a59376001a051c9b9000d02864db8006813b26d400340979366001a049c9b1000d02464d78006811f26b4003408d9356001a045c9a9000d02263e28006810f1f0400340858f7a001a041c7bb000d02063db800680ff1ed4003407d8f0e000a03dc785000501e63c0800280ef1dfc00140758da2001a039c6cd000d01c6365800680df1b1c003406d8d26000a035c68f0005019e344800280cb1a0c00340638d02001a030c67f000d017e33d800680bb19dc003405b8ce6001a02cc671000d015e318800280ab18bc0014053800e18b40024051800e18ac002404f800e18a4002404b800e189c0024049800e18940024047800e188c00240458006188400040438006187400040418006186c000403f80061864000403d8006185c000403b86ba001201cc30b001100de0ba8004806b05bc002403381ae0012018c0d3000900be0688004805b033c002402b819a0012014c0cb0009009e0648004804b031c0024023810e0002010c0770009007e002802d000d0076002802b000d006e0028029000d00660028025000d005e0028023000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40da081cfdb020504867ec8120822b3f5c08a42bd9fa604420a4c35d02920af47e882cd1fc10af615e8fee86bb3eec1adcfa706b33e4418fcf7b05673da4097cf53024f3cfc08fc0d11e5503be76680ee81a30acc068812f024e3bb4765811e81a3034478e42b39d6a0a3e7468ea081cb387407241559c36039208dc15502360acc8e0411b823647220aac155051e0acc8df428f8236471a062c0c523020a3c8bb40c5818a462a15fc2bf22fe0a3c8ba42bf818a4622157c2af22fa0a3c8b942af818a461a0a8c151056a441a0a8c2152229053e0a782b52209053e10a91128297052c15a9100829708548874135826a052c082902282970ae48184135856e40fa098c131026a04148104135857240ba098c2b7207904ae0958131020a407a098c2b9205904ae15b903a825304a40958105203904ae15c902a82530adc81c4103820604a41668fe882530af47fb412182a204841668fe682430af47fa4115829e04541668fe4822b0af47f94111829604441668fe282230af47f8410f821e04d40658ef30255043e0688f2081df03bc098812902423bba077c0d11e3d039608a82af01ca0444077810f057d04ce05e819102b204ca151c2c7028a08ea14fc847053d0a0e05e848d027604ca140c84b054504fe139813f05060a0214cc0b905310706000832709160c7a0adc0bd031e056c09940098012070212dc6e504b508a61148ce886af02ec0ec41e38012078a180c0dd06010d563908d930e4d0d4e67785851ae216020f8cb6903e1036605f80d886a31614677434f8b0e33ba1a6c40919d50d2e0008980818f031c6514349800a26f21a3ca3f19d1032606485fa868b02fc36c4343958233aa19dcabd19d505863d98ce102c10ce6000831e866b2afc675433380061a12061c0c316b90cc65248ce8865b29046744323948633a218ec4bd19d90c6e05e81328633102c6754317882233aa18ac40f19d50c4e2628cec862312ec676430f898233b2186c4bf19d90c2e2618cec861302f43c5426784ce339a135c26b19cd0c1e0648ccc860b0ee467442ff875e33a217ecc5119dd0bee0048cd085f3313467742f798ae33ba16ecc5319dd048e6278cee822f15fc67740e381761a52070c7d117d62012065c12301963b4476387691d91032e16e81171d66032c08b8eb305ba038c0708ea51d1a045415780e5022203bc15f810f1c36343470e40cb9d3e3a8c06580e081c7038c7454251a182094486141ed8ca207b2179cf4f109e3d42178c49301610ba600485e30c1904264238108810305ac040884b016d0b9e60082e197ba37145ea42bf857e38ba08bc1171d75072e0e5919e85bf072c8ce42dd822e3af2072c0e51cb50abe1578e6a85b708e469b823c85af45e4601917a806f050c01b823a85a741ac1e2906c85a3430457490c2859b3f7c06e8fdc859341ac52a906c858b3484222421d99da0cbc2d484bc84372b945708cfa82e729cc53b817319dd05fe676832f0b2e12f208ec44908ce111208cc189058e0aea089c54b02fe1442078c9d10c92283a074c7d70fba02ca06ec2f119cd036e10e821b0161035e20e8ae919d503561da8ce8819f33b4247851b0979033605c863c80af1f9c3f080b280ab41ac1ea906c8017035416280cf01b6037c77d80dd02320334005805501ae03a476b8ec71db203c402b8e8b1d921bec72c40579cbe39dc02b8e8b1d921cac73440579d0a39c47418e991d56015c75f40cd82263a4c08e80cd1d4d046608e80cd02323aac760800b1db10b160688f2481ab3cec79c82c51e4e0352162c0df1dee04b40a0812581a23c8a06fc125058a045c76080df02323ab2162ced5022e3aec7598ed31d9234bc763411781be3aa475380f101c3034c74740df81a6044c74a40d3822e0b1416480df01c20afc06942c981ca3972162c2af1cd90afe716866f1c550af67f580071fd90ae68128005204d0ade81982b720660ddc81a42b799d2271c81a42b5a1f62d5487e428fa2de2fb48b841cb99da072c8cd828f2331072e0e58cee856746ec06491bc8237470c00491c48233044c74c811b055e035c73a411382320acc0728112856739c4157ce670d8239a2155cec71d921df43bb80b6854b02fc05a42a38c96202214fc7a7107d0a6636e86450c79098e3d986c104c50a5e36d86dd01650a4e0c080b2852320f40408065016d020641c808110790a3e2cd8cec851b33bc6428b5f18990a263ab806f050b1d8c05b41fd83f607f405842839a3208ea140c273027e08f213fc9d513b602ca13ecced0a3a124425e427b89d213ac05a426d894e129405842698a2e148467c426594c629b405b406f8eae01bc3a94261957633aa12fc597091e16220d3cadd034e2b4a12ec2750169096e34e871e84b321a44328cfa84af272405942558dc22c7a0e5d1992336072c6338cea84a71d9c0d5425195f22bcc05b424f8b521022126cb91172e33ea124cb6316c202ca123cf551ed5090e7d182791f4908fe56e8d9915ad08be5618cea8457123c0d14229934a303c0d2407b8b3e08ea03bc07b00ed089e3d68b82818b460c0629184834f01c40d3422593462e0a111d14d229e2e745cf80b683af269464281d684431f445ed421fa12642a210cc7d11812270c0e74215a212030c88541f3a34a07ca0fbc48f0afd07d6674854b076507ae0f581ef1711) (ReplayFast.packedGroup 6 0xf121d8cb2d166e33ea19dcceb08920cea16bcced05ae0ec21f8c2d707e10e9622c83a48297102c22c814a855f0b5c157421588b208521c1c15507050ade20482b6820b055420480e5020a4182095c409025504c62048130871b10241c640cb82aa032a097c0e50812055409790b08223055420480e502210c7e072815508120c7a094c0e502aa1024094908681a303940aa80d0824f05540728126823f0554072811e81a7055407280d2870f002c1c3437985ae0de2062c2d701890e0616b8380857f0b5c15f42b585ae0ad21d4c40b07510e9e20583a6829f11640a7415188b243a40a8448388164482240c40b224511fe37286e9016511f659b830683cf262c0f38cea88f7057418d4479925a11c20c9c18f032602c223bc2bb1a5511d636e87e7019906760cd819d016111ce1218fb08513012c32f828888e325443f2892486eb26841ba446f867636ec19a446d9f460a2c7d244699d921da476344658dc63a2a231c19508c30bac15d445f9276200222ec0e502aa047c179824688b70b4c82f8457a08241221fed07520ee0b4c82082cc870b07141bf81f308ad043e5f583fc81bf270c5ed400b82aa0e140878f3d03be037c005410f821e002a0efc1df1e4d102e88b8b652231055677481471dd50396072865502a91026204840b19d511668768b3921d5115e8dc811a81bf037c06543d787ae33aa22ac18908a7150c288444d811a028456d4435886a2e2a1a0c33908720d046748c09068d112e3b2876719f511266c9822e888f0284049833a852333a4604866d00ae0a42221c5450a2106d65f581b4888319445f580e903c110fe1948438887b33a4604866d068d10ee5088093141d041e3e88106880702cc02b87a1080510e619e8338886b02445c144318b161622216c3cb016910ae2dd8588820f211c3ca81071b122022214c51319f10026640800887ff211c05b407195a60ffc56e8071016d0ec68a383b107e2109e8ac915b039a44e48a04425a092417a0efcf4f03be3d42210c06110050f966748a5307c905f60b6823f02fa266c35a80b6883f1aec059440381ea100a20ec7a717160224420441b99d219b45a7829108332b9c35a8ad887f70fec4024417824a050220ac14504690fd652983f488272dac1ba4411828a0c2a004cc050011103e5f58bd686eb261c1a5421186ea0dbc058420f841e0844058420584060814058432399d20c8c6de816684332fac10c440da1324282205d00703ce4022204d00713164022203cadd00e22b4a17ec78d06110b7616e8dd905f9100e059878f0611100685c90ce867f0cfc19c43ff99d2265c56e80a106610ff60748bd687cb0f9467443fb9b3e200a1fcd14522b1035e06b80b487e30de415a81c506fe04940f9814085eb0bd467c43e587ca36f41f843f58c9e0fba1f8cce90cc630240b343ef97d60f9e5088dbb14250f96674866318120c8a114c66d04510f8e0b680b7132e2b72032c64f1422019440143d98c9a1d8c39243d782da02dc4c4834287a71d8435a875887a333bc10383cf8b3a045a089c51d0225038e35d80e2879b14e428843c996621944354893b0e3d03ae2d68cec81cf039c07580b0819b191c0664185830a02c2148c3470646023414843c78fb21f5405943c58c9203321e0c48d091602c21dfc6a50ec21c8a1ddc6f716461a943b089310e450ee605881fd02650bc624882f0862333b40a2852d065e08746ba8310876f084c67343b586520ce20acc15906350ece25184a101610df637780e286db0dec1be80b086d344ac8a14367a25644f20a5d11d21e2052a1afd0c721b50d7684e90b686b742748584359a0e2421a18fc10520b50b36822905a857b411483042b7857a0ada15ccfa91f790ace7d48fc2851f3df47c941d99efa3e620e5cf2d1e8d03460688f4082c73cb47a0414982920db48644149825e0da4859412f825e0d9c84f412f82520d7c844412982220b348394111820a0ae482e4105820a04440948149201d041608290468223049c088835d1fa9049e093835b1f7d049e09383591f55049e093831f1f29049e09382b31efd049e093812f1ed9049e08f81271ead047e068811f1e85034606980d11e5d02ee548869b0176221c35d81d881df17140b140d381a603bc1478eb8818b03140e54381818a0e021bcc37907010ec68a5915e875f45248af43ada29645721d5d14922b90ea68929136874f449489a43a5a1ce05421d1d0bf21a90e7e85e90d4873742fc8694399a17a434a1cbd09321550e56833907c872741a483e4391a0d241fa1c6c13520a1040e7e4810287173f2c08143899f423eda1c3cf751f11002e0058f62870b002c7b040d3870a034c74843859d1a3a9208dd1b3023505068d8811a825b46cc8db4125a36246da065c0cb1e95043e0658f488017032c0058f4c81bf043c79840cb870a04940a0812d0196037c77c4385821e3cda1c1c10f1e65046e8da811a838b469c0e241cba32e072a1c0d19503950b7e8c982de86ff464416f40c5a2da03121bcd16b01890afe8b482be856b459c15f42afa2c60aba0a8d0f902a1053e87b814e842b43d410a82b52205085610a911086db42bc1b4d09b06cf42141afd06f059b416415cc105208504d680a81348263404c098412ba02204aa15bd00d025104160a482b70572402c082901a85730ae481442b7856e))) (q (q (ReplayFast.packedGroup 6 0x422a2bdc4731ee115e62398f6e8aef0f8484745758ad632ec0a2850309f615cc27d8503087915ce5af8c8505ee03ac18e456f97a62f3c492432382ea0c8a2b6cce9169e199c1a3456b99de140c27d843c8ad326945c6434f99de0d3c6a881168acf254433284f28acb349c222413b82760c6a0b3c05b02cd10f60a28599063904a65a7843c822311cc1f0846502220d642a08128870b14fc1c083848ac72d7c17345618cda302441e42b3856604522afc64f016d147e0a2851e8a83415426290568a7f468464991a287c342041f0908114ee420a1f0cceb07c2420a29bcbeb03b90a2e3918d870e4d0a1e1458287016912fe09d815888e73d941048f66886b339c7c78f9b08e50c4e677859707ba045a0fbccef0bce0f740fb406d812233bc036430f862634dc187434b84ba0b6a086d155216a45048658536812302446758a730aa5024629f8091180210d403e810d0a7a154c6208a8d097d0436677806c812304342f78090821b33bc036409181222d54237834a8123027404880a30a7e266c0868541088a113c59c865117d628322a0ca930aa50d2e047899b15ba06cc03e8c01086904361bb83730a8233a4607810d00fa02cc0d9834a8a7f023c29f455d99da0cbc28d80fb05e20c4a2adc4b1228902460488cef00d908865f58220896b1f94173418d927212d2067cced065e033a0c2c18d030908f609f823c8a7f266c29f455985720ada048c091133612a2048ca87011e024411f455799da0cbc2cb83128aab0d6c1af423d84ba02d404c823c8147023405184a88823166411d40a5891e1664208408f811e02942544553933612a4052823e826704f4099454f964a2ce4222454d88ca3acc234811e81a71194069409d81160274254454988ea418a2a0c37319d2303c1bb866b064508062cb848f03ee35441a7406d933612a4673806d19da166424780a5040101b64cd84a9014a300421a807d047e01b429e87d118022f6c5f5441199da14742084201840208fc62583ed0bce045a29fc06d00d62b5a29ec9cb13a202ca069c46901a514ee5ee8dc917b506665c48dc1171506460c8819902dd14e608a8fad1f8114de019912e8a6714cc17c453583f211da017c34d005e0c5a141cceb0d5214d20aec15d050504562408114856f120415b4121890204821c5c4810715040e240810282231204088431f89020c7a094c481025114d66758c6504c114ce6d982f68a631b845928b1e86132d7c5ff8bde85af085416b9127225d02163d08309010a2112297c593019114ae5f6843b0ca114a659886510e3d149e0a282c7040a025411a4525808a010c33684f28a3f16a411a44db8cc6136a28bcf4f10d63d4228ad157224e0d9a280d14d229e2e7c28043e3a0d641b402a842c87af012c02883d685db0374176828907a60f8a255c4ab19d5144e139823a806b00d418944ab8956059213bc27704e233e2287c885110e02ca132d06b04ca41b21dfc4a51b0a0efa286c7730ef2088a240cfcf12823f32065c4810196142c7a240cb81963d72285cf4f1ea2351c79e4501a29a11248a740cd8dd2033227fc061016d08ce6a482328457269c19e8346806308ac677402b95a6372c56a4027816a097404c802b0062009c06c40db81b6135418d44fd81ba19b441e44df86c6137a279c057107113c636f8924838f2bb40e344ef82da02dc4cd8adc8533010414c44df889e1112252c6a50ec21c92241d155057d0a660748298862b33ac18a8d19062d0ea669282ba87130e247cd8f8e874f2c8453d8b1e80e71c84039871e82b704f40ad415182a20ea2095c151074d045608a812a8903032c7af43a989020ea210ac481226504d610a90c721c104c60988409026a414a23cc131209d11d6098904c842b0854241414fa1ca053a21fc0f909bd06d66008b5f036910e636f847886df0dbc1ed843e851301241444375937e0dd2209c9cb08250df643f869f06f90dc61b8843888df274423a444989f21292223c46f19d500265a680088127024c67580a10892111a0e5c383039513b664282f689d72fac21d44e796aa11141b98b4f19d11396677826d022d127667785e9022d10e624e843889c7438c0a743b381f60eca270cb6516be045a160c2cb058233e226fc0fb016111d6332847489bb1994066429199d20a4421e42dd85ba33ba148c99f0521136e425883e89b31e8417e442b842610aa26ac497093202c21d2c3a5074d133626682d119d5009e01280270471134686580338906437c10a4031805e00cc11c402b805600c411c44cf8e46361439243ff90960ffa266d0c10846430a263c2c919d113168358d6b20d90d7e1af814a84af273c12b44c38fc230045b18bdc82172ffc08544c18306061c05844bf9802015c5ea437786ee271c67444bd8ca22504400402d846a00b411d445f8ca2117a1b6c0f906d9076e8ac82b4837f076c0df425d84e6097225dc3dd0b3a16221a9ccef0b7607fc1a944298a3210a225bc2bb1a3d12d659286510e41129627b80b5173a1292258c481226112be09e8cec89571a9405b44a9971a368c5c344a79102319462c44a5800602da135c9a30695099e673826b1a36099a251c9cd036912865f58be0893f303c086449b99d20b2483a44958a260f32142c761050900ee01d80b483ef33bc2cb81f6890b05bc22cc5990855102e37987d90cce) (ReplayFast.packedGroup 6 0x3d642bc4139827211ea106d0750af904567d681148417082c10680b0822b417c7e08115209108be117914e85af091c14741f3882e0abc16f81f28527015c1494281a0d60f2c8364241848215f2133c4b1231e099a135cfc10229099e8a29159056a0e12131cced0b32051429684d50639049e09382b684a70eac25883f907e108be27b84f9016901665af8cbb0fb60162100c217097d069659089cd163d067e05981558d760df20a5c31f02220d64080c2d32081037621e8cec81272d7c65d8c85094d02461668358810b261c135407d95ce111a036c27f0ad9019e67783dd040100263718b310011018e09e831a80c3192c3b1835480b714f40da405993861282004c00903f2339a004c05914e6140c27d85070a1214146008009128224c46c28939127e052c15d83a901ba1f4402d845316be32142a9808101da129202dc7d101ba29cc674806100fa15843368b4f16da0214673884d0eae094c176400989f6140c033806d00c61f44004805b02aa051c0cf405b9802141428484fb00ce01642818b5f012632143e88a73012215c41ee831d00b6051c3528281016e05b404e822e8127118c17d406d8012150c033805900c601b467684fb0a060bec27484cb09921f445398c0119ce024c133825d0006067c0a383008127339c5398ce90fa219b45a7810101261f441fb831d028e067a049c09302aa051c0cf41018cda212c26d876309fa098c3ad406d8fa230042a18ce9108e19b441f807f081101ae3288beb03c1018e02c8a730a0613ec28385090a0a3004221854b19d232140db87a70349002616b806b0fa2018c02c8a730a12141460089411262361449f82bb0752037408087d100b229cc2a18ce900c22d3c00485610cda02f40368757109a316c225410196be32142a98081094a0f4c0808b4509cd0b5e16b84fb0a06019c03187d1012205540a3819e8123300402c8b5f09f6140c03382fb08c632143e88a7305ba024417b8bb501da0ff405b86a50a510bee1878cec85af019c3e882d717d60ff216bc06b05ae0164539854319d2019c3e8850309f630043368b4f05f6024c0aa8147033d0c060aa816d19da0c742d484ab131208ba17dcced0a0613ec2d4831d028e067a049cce90956265c049832c85af019c2a18ce9108e1f44600866d107e01fc0cf406b80b229cc28184fb0a0e14242828c0116be110c2a58ce9190a06dc4d28b8d01060692031c0630fa2016453985070a121414600806b128224c415d83a901ba0b5c2828509128224c41d482bb01ba140c2a18061017a03ec673848519d90b5e5af8c850aa602041e983bf16aa2d141624081821202dc32f808080d7140c27d80670fa233b42cc831d028e067a031c5050296016427d85030a0e14242828443190a2d7c2a58ce9021630044d28b8d010629cc03186a500d5018e033805914e613ec28185070a1214142218c850a9633a467380630a9633a44d28421169e0c02031cb5f021630044d28b8d0106018c0b6823e834b33a45a7841900d5052e4a0893105f501ae67489a5169e13bc33081a480b32cc42848cef090224ec498820701da250428282bb0a06052c60082fb00d60fb467387d101ba33bc02c809f05ae166467642d7866a0d4202cc10919de133c02c828502da05944cd83cf047d01ae282850319de081c08b859919d90186030806b0d3a0b5a19ac2450471059e4cd823e80b71f4419a816515c22b9432583fd0e3e1ca45f28be90ef2016c67d80dd12a612da031c64b08361ca45db806302cd12be14283548903019c3e8850319de13ec6768599063a051c0cf44638f4e2e7c0cc44218a0603a407c80fb000202c425783b88837192c21087288813194440443fd9096192c40143cf82e203ac1a84357973a0d22143cf3d050d019e0338cec850f03441434303857e0e12180c6bb005501860308ce885f7118c67342d78d7629d41ab420581f60812148c1f908c50a2606282df0811017e105805e850f091c1794241a0ae33a4825905f07f908ee5a982fa83770c6c120823a80fb33a4035807d0a4905867d182871f4903be180816101de0c0a0c0c2850512197c6cc875c80df2d1458f406b99d22d3c336875300d6018613f806e80bf04e418d405980b61c9402c805f1079016e02d80611079052e67783dd079d048e0a2815480df33a43368b4f00de0a42033c06703f2339a033c2d714e6019a036c54319d203dc2a2866d0dc6300421f8001169e06ec1e986bb09e60a445e48bcf04fe01f4091406785ae2d7c0a585050232037427d8503028a055407686e3090230042b98c85179e2f4416e841b19ce0bac20e806d050a13745988431099e019c35280b3016e197c0c0441b8a86151420d44818a0613ec21e443194e6268c20943418b6610c2171cb4f06810b0e16182e3057511ce18f835888cb2e545cd8cfa881307140f9841687c344e48a0851486ff0dfc0f942d789f6140c21e8cee82ab03ac18e414b8ad629cc2ba41498a7e0b5a072c3e108ca11cc240814b081203940aa814921b51176239846508b90fc629f83f086b30f841ac410588e611942408104872f0f841cb421f87c2087a097c3e108ca11cc240812e863f1194239831e81a31194068412788ca11cc093411f88ca047a123c473048d0e1e2398386801711cc0058f751f15071629f81c483e714fc0f9457d87c2)) (q (ReplayFast.packedGroup 6 0x51413e42599baa2f5a014c02500520c6212acb3108c9082657f844a83fb0ff48a641eb9662096a0dac2f103f9067e65d81b482d333a44e18bff02d105ce5928a8704a905a667489a5169e0d1a0a6c9c317da147418441238a3a1152003c373000d02e659886510e39001e12c800701722d9407686df126219441aa8cef14e6321417c8cef113622643ed8b5f17d60abc29e82f717c2316c5fa8bfd089502e60038cef04b21b7c076814d11363214539893100c233b405c85290d4a059c6778c8514e62d7c218844102460bda0a6ccef14e60a32078c6511005001e003893102e633b4247854b0bce1f6c08981950a222fb428d8651166201ac0d0825b00f2067c29e89871312019423f846081cf0f54216400799da123c00383e919ce04cc073400782e6001c43f887d0fb614f404d86f30cca0f1204dc1690795001e0038ced02e60964078400799da16640ca81730412123c12c854b0bce1f6c24a8511022e0b145f685191872312c44c889b1892119c2358ce70a7a06a41a082d517c205340038bf517fa027c04d821b088d01be537806e81e31664104848f0bce045c44c889b01e100d601a831c82e733b424782590a96179c3ed8113032a1444076851b166224c4328825b17da179c24781ed04ae07843978739076e104c4c48ce717922efc29e8a0d00ee11340b981ea850311ac2dc82e8835324cc0d4420385ca0bd202ac20d04060a0402a81610ab1096612c8cbb19dd01fe03f880482e32b940b842599976096216ac3410851096612c848f19d9059e0b68167016d09661b984a705aa152c676851b032a14420f0c6df1262078412c42d586e6129c5f587db19da044c16a89310dbe2cc43288061077e078405b8bcf08750b56676859905aa339c1f4813301cd0b56253834f19cd096649884ae81730dcc05c413383f604ca0fec0b103fa04ca0e4cb310ca2072212bc93109e102e612b8ced092602e4193843e84af02e46768d5f0a9608e60ca85ef0a2106a659781a881e31bdc5a280f082e32b840b6864f02e103c612b83a681732cc405c81e719de29cc65d8beb01e20a3421881c28353329c62f8306833f2cc425d414d99f209dc16a8238826f04dc0a68040832305a40cf417184b2200a05cc5e701720bf467683b90b320fb424786df126201840f3854b06e6064408985110fb62fb46af8529166219440f6806b141a06a4142808d047e0edc0b883508773166424785e7040e045a17ecced091e0bf41f48ce703fe04cc07342fd99da166424785e70172081c08b417d8f460bf205cc0b9091e33b205ccced01da24c405c86ed00c20eec53d85e706e6044c64284ab168a13ba05cc0b9091e33b205cc5e706e6152c0be83eb07d20fb40c880b90a2105f667680ed12620dcc2f386df00c232145398113095605b40be823f16aa266c22284b7016d02e667680ed19ce24c436f806117da1f6c2f3837303ce044c6af84b907722cc4328843100d632140be80b903da283c0e187390add12ee3288beb0a7a283a25bcb39077d12ae3ed893100d5129e2f68cbb19dd0dd65b3837482433eb409043a9875233b2252c64d0ec61c82250c9410e410b866238c4305c1126e83c8396890b0f8c05f826485070a0c255430f99d2415c169830e8507262419d41238a3a048a096cb310505046e096811a8903330c37b81a4842f085c0ae447d83fe12ea114cce9169e08a2066c66b019901f6353807c80970124025414fa196053a1f8c2eb07e10ade23c906281df0adc1324039807203ba232c6a515ce2b12230c073016d080e82b8ce92096080c82f904105a608321e9c1891a4a0f4a0a0cc850ad10496092814088934104048443da0f21052210c3dd089e159220dc3e9087d0e2e0bd846086b341041014353933e1022166d0bb219d080e15e820d06b20b2482b82cc827312242cc835281b7060c09c405f80be10fa020c0150022036a009c041007a159a006c013001a149a0adc48d0406056a098c38b0261040e0818130871b0e2c1c641c582060e32096c1c5025904960e28124872f15dc1cb44178aee429a20ac5772149032e065857a82433f1c09044039eb615e219ac33519dd0f5e2878402855f0abc677413983f604e202ccbff00b104a60948ce880a7014c1eb44138a3614aa14cc03d053105e624c8178814b029467644118f9613621b7c48b06dd102e4e2840a881329fc20943cb84920f2a1fec465229d030e53280c2866f166408b42b3866e0ce20a4d18f029108be117914c83033eb415941518f5a06da0a4d0bb219e138c0a881490066432c85690b48097012c0c043f9942a371450643f78b32135408b43f1858e14d2036cce9134a01b21e9c2c7040e0aea0d2cb4503490f3e35a834485bf166420a4245858e33bc109859905be33bc10985eb01f203ec26a8351048a045c15d818302dd0f2e29e808501650ea626a80dc848f091c0ec438587ba137a157cca518be0bda12accb9139a2d1412a4289856a0abc144437d99d209fc1be41e98d7607a21becce9134a04a21acd0770af90ae66528be7127a11f20f9d12f056a45040629155038a07ca15bc0c107c50a9615c82b6840345348a7822309f213dc152417982f2080219ac4d506250ae616b82b8863f2e7c224431b8afa131424d430fa0be0832180cfc502410bb62f6820707510b7e0a2841085bb) (ReplayFast.packedGroup 6 0xe1e1b9854b04710b7634e81ae819f051c6768597019d081623b820481a7034c16e84030a16058a08ac11504190e0e2f7838284ef091c29c826b048609da068ceb308d203421c1cbeb0bea10ea0efc2d703be0a3a1b2c17b07e1028604b80a1142500ae5a7802a861b058c16b42779f1a0b5a03dccf904ee01ea185c30b1abe0c3201dc557006a00ea090cce71f1e090c7cb812082070e1c0814351a0f610521a3d07b082d0cc683d8396864341e420b431b88f20c8217ec47920c90b6e23a832084d73ebc13540cb81963e12005c0cb0015076622e81d8851f117414741cb88ba3e0a069c0d303950b66069838285330b6c67640ab8faa02aa056c4c10159044e1b281128127121c049418596d20612143c01b050d054e0a98ce683f707ec1e94257990a0d42112c48907d9082e2998cee81531dec0544085996a0892022c00f041500fe4e58084807b00fc01e40438086011209bc18f026d03364e280cc82070e241988102849f276c333829882b32cc40ac41858f5a127a038c51d030a144202ec05d00e104ee3d9813a841f0bf4676405d80ba0d1a039c65100e50576187831b041903260fc8ce6812b33ac04a824e8187169c16c8451019102c61b585e70a2102be1b28195022502b6107815d016102ae44c895104ad02a605680ab015202bc1d880c2879f09e4673412f997204ba1c9cb310561037628e80dc8203415c6748321072a040423a432b865602d21c8c65f06650c1e79e82f3060d0cc621a8300858b0b1440140dd891e0372143c017003a009a06bc287051d030606080d686430e441c9854120c5058e0698162860f3d1416e42f9970e37545c242b18ca213aa0a6c36502990ab6425833281e32fac07842a985f233ba14ec01319d9017602e833084e70b44206423b86420aca0aac6a502a90896645895517fa08ea009c013044a33bc24b8499087d054e139815284970ef41e18026844b03e400980fb05e22d9465d84b4842f050c28941a38ca206e20c8c7db04ad004e00982b1055210cc19b8013032233a41b98cbb16be12d20c8c1911976004c21982b105520cda0c8c01308660ddc15882a9066e08a41b987e5085105e603280b6829b146c22940938a36110a009c01319d60ac415483130125050654880e28227146c2a58510812724c465d86f908e2226c44c853d033d002628d80090a21004e00980930826004c0a282b11976118467380f701f6116415682a90df20a741fb859904ea09e411a809f02aa05e45af81911802044c5af8145197605340a0831f0615044e6748113096906464a887e5009630045398b5f083a059a0bcc15d060d05563b08ae7079d004e67380fb0826116415882ad05520554158841319ce0aa422c846101f60ab4009816f066d05561fb81a3066e092c09d816e8027055405e821702f204ec3d98c0100260644124822488c3339c1588c93190a068a22fca7314ee0cda209c0ed0df2116414e82a91262104c294809f0b3208d40a381a088b333bc37c893105ca226c44c84558a7a067a0dfc04d037d0f4e09e847a841704f400a820b0b3200b21e4c5e907a50bbe0a38145035902e61e4893b0d52367405c416b8cbe212c0b5428185de151c140444d8abe0fea042cb6101090d466778c9306a2084c673444581d2092429d443b8fa22d7c6008bdc87f71f441ff83fa84a3094400180d688730dac11c443198020422216cbff028110a65af8bff17a90c1e0b783ec85f332141838db305f1108628681fc81b31da406c435593122862018cc930062339a0acc35500e613fa06ec1e701b903d665d80f502b1104e36f83c883c7302c5ab81e2846f16a411b4337866e33ba207c24319cd0ff636f86a516621d8432889310e510fde2cc820705450a0e6758b3105050fb60ff845880ab015467443bb87ee33ba0d2ca6f03490e9e44083fc80db24c41f64045808a0e9a01ec03d00d90d862478b651802088209bc00f026d03363f180cc80fb01f4675412d825a33aa042ca710109024e53980928083003c02041c186c207020d4cbf1035104ce249813286eb29fc1ba42b998c20ae209cc13919dd055653a815481af035c86043b984260b0a183c4ed19dd0bfe2f3836b08410a865f587d1039d0086182802105fd06ee0dd8476852b0eec67541bb852a0a840dd40c181820942171c93f060d05466768a7319d63744549916108de06cc05e83b9017a45844e1866d02a2121c171843e877333a421f83b906520dc4207437b867e089a171d16106f60ca4171440f934e089a1feccbb087109f667685a919da0ca413e415198120542181d155231a0c0a0f2cbeb0ca207921f6c94105210e9e0748beb074d0f2e5ce8284846705142d482330a3d035e86184cd01ad0f1614280b70d6a1d6a1ddc32506990236045808d14250ee61b680f901f610fc17883b4874f1e4422f40c98bba0322091c4870bde0dcc091432399d230241914237813208da036cce917fe01b218cc54f0e490bf6194830c85ef194449f872085eb33ac2ce83dd06990ba6537848084b309645ec41c1867a0702172ccbb08e105663ed840e827f07e4163813e81e70d543938721013e2ce41a6408983f2063c09e8158810f022404380f2844f2d8c6008226825f30045af84a281cb04bc1af80e505a2426216ac9a7076900ce8668032858b01cc1ff427d99da)))) (q (q (q (ReplayFast.packedGroup 6 0x45541b3914d229e0d7c23184f904a103962088284815b29cc16882291ef23a7c1838f8105b2032c21a8121001604c418d821920ae0adc07a8beb21ae339c02681ff19da16643e882f304863e3c8938f3d22722d7c6428c010ac607746568ca518623ee406882a5215a412c120839904ca0e9420084e30ab60ebc07b8eb308d2154c056912f09a242d485090a3212e052c7938145058e003409f802d05be0f8c20280fb0122098c82040ad88d23004110913905e6339c1218f8f22c2449c67682291ef23cf474f842722820a248aa8367229a453c190846309f21214072865113ce27b412a80ad0445039682080e51e4e051416382a3005a09e40aa8500815b0ffc1c8404d825e08a47bc8e9f060e3e0416c80cb086a048400581310636086482b82b701ea02ac7dc82f319ce090c7c79161224e33b479e90d701a20a94825824104ca076c1798f79054a086482b8ce704863e3c67682291e7a3a7c02682152142428c84b80ad1e4e03dc75984690295085667681cd21ae458413a404d85a20e6c86b821920ae339c0fc82f304863e3c8b0912719da08a47bc8f3d1d3e44e45af8c0104420ddc10a90a12146425c2d4822520820b4c22790ad01ee1004759845308d211cc8a6914f1e4e13dc27c8145058e08f4125804c844b33b486b91270122100c023820108a642b42004215980244e489390d705a20e6c1d2916119da0b3421484e3229a156c2318379215a42d20edcceb2132428411281cd055a41040ed90ad01ee3c9c1cf90b51d660e9421084690296138c1ad8214855b339c0fc82f319da3de479e82ad01220c4400f8403028a0b1c11e42ada2c2449c86b8ced039a0d7421084e3215a0e7c1564225a1ae449c676913916be300422e914d229e118c27c825107360e9411290ad21690c467938ce704863e3c07b82ab9d3e0aaa026c04d068d0aae759846a844b1084271912719da44e4112845c81a3034407b4225a29a156c231837881b7122411280db083502b62d4800d06de02b2068ce9f01a1076e67685a9062104461558110818b449c6768ceb212e042c850839f216a0e9421084e3018a156c26883af2182430c266841d160a076c09240ad81f602b207ac49b06620b4c22b40ab92a232ec0c8889b015611bc07a432d88de102405940d79d6611a406b430d9e4e0bcc18641fb878a1b8a0cdc19b03f50ab61ad83a5042b00cc10a41e9a272449c67690ad05a20e7c196407f8fa219b46048b310ca22fac4e183bf00fe05d40f48763055907a60ba8355016d06165af8ce9030a321401d81e90db60df213ad12719da42b41688399080242d41d284e309a2085211bc275046d11c65f581c886074564181446b88d204421f8c55506d10f8667785eb06690cb61ad83a509a20d7c1d7912f07c20fc20f4cce90cda2d7c6048185190a26945a7837d065a07a4051828488cb0d7c1b3433581f203ec19a407f908e01fc41f43df87ba089204acceb07be0252060c39f2132117422990a10802083420180c088c32e7c1bc4439a2b210e222ed0ad073e42d42108452860f0b641834439a2820c0e2158302871324ec0784379875e0e241bc914d229e049427c843906fd116e6778a8719722d7c15443ad86f20eb222ccc01044104368ac90a1021a103615f840c883f44bc8ac9141090610321fac9c307e91036206841e84a72de45b79139229e094a221c14f04a5031689380c486174284133c267229a453c27c839f074a42d421084e30ab60ebc133841d229e046c5cf830b0873094422c43ad875a046a214c39b059a114a0edc30b0a02076a20fc30b0249099e1cf90b5074a10841d584e304cd031689780c4873b0e6420083a50739075e5a7841f03ad0e261d78442842b44bc10a8429084e0de421c42b5a1420e22062d12719da10a421382b50616049406283af0856073489c445989a20ad4897842687130e7c85a83a507120eac27183790ab6046c8ac83ac88a70e9427183ab0ab6110e1bc9159087304941d6c2b506fd04d6865813486cf0d9c8ab4215842a0eb221bc215228d10ae25883ac885312c48a34421a17643421cfd0b9073d0e2685c90d08017002c1c44379a31a0de21c0d18d07010dfe8c6837e883b463c1bc440da31e0e02185d18f06fd0536243814c80cf019c67741d9861633b20e5c1cb03b1030e29080c283f712340fd410b883a042a0e5c0d303950fde24383d38a8a0b2206fcbff01bd0d1e29683f6864310843ba840c8593146c21c426586420f4c1a3410ba0aa33a415b82c8809317ac085401f803e00741f14047808e01241324403802e00641f142c9859210f21cec4e304a7463c12943179d660a3a123c5b30b11055e0b78224821712242154083848e100a01dc9a517fe2e34041810a806b33b467585970a5a0cbc227831708520d8c01a8157007601341ce442b87ba165c2154433965a293c5084429865e165c017441d856e0d4220bd04907d910560f3833887db0bf41f6431799d60cbc2cb831688270a747dc42a599ce3e3c12182a480cf179c033440d8a1a088c3bd81fc86a310f422d83508807090c29c43f7865e0e720aec15d06b10e8e82590570482417c850834721760e8c09582d1219d0e4e21b90d682f30e4c0bc43f1884e0a221f1c3e3098d0cc624d83d306610fb621e835107a7150482f40f58a7a03d21cbc6df077d) (ReplayFast.packedGroup 6 0x156c1d78ced006644bc8a0842706060e048a6914f02362e7c1bf825108ca0afa016c2c719da05142cc820709aa098c0168037065502060ca82f1022500de6768143006e076203fc48f015d0036676852d0b320cbc00683a88017032c005407ba272449c676810b061501d62808223005a2504252405389c613442ad912f075e109c1d6402b8056014c2f58cee80a7014c01585f50ac61f42029c5ef0055013689c912719da430486184cd05a22be42809099056900ae026822900a600ac676836f19ce066c21f40718ca207b425082ba80c7023c04e80a2809f449c271855b074a33b42298379009e1402029c02b009a33b4029805f99de081c0fb405399ce33b402680530922124c21f4039a0960bf41988039061e0d62029c229009a00ac02f80530ca207e41b98ced0b521b8c031894100de03e421f819d00e1018e2378c8517d61f446008b5f0ca208a4026837319da00ac2d4806b01e20bbc0318ced06520f6c19f820f01e60f2c2544063990a03e421f819d017a018c0d987b30aa62e0c14283ff134607541454071827a06ea037c5a9042e11bc6428c0116be0ca41ed823b067e009c1138b830952000c0d987a70aa608fc0d38285016e01d45aa831880bf08a4026802b00a61b7c02f403984ca00e202fc93103420b940cf8079113614f2029c1f906e633b42d48145001a14740c482c7054609f40618071063a125411982710a8e0fcc03d812f023900e61cf845308ba09cc200402b99da00ac01c814119cd00e674f82d91ef2032c183843519da0134675802b19de16642478207093a117c12b806f1f720c0408182d105e642b489c9097224e3e0479e8ce71f1e014c015804d19da42b467582d1212e3a7c16c8f7901960c1c21a822919de16642478207093a117c12b806f1f720c040818f8105e63cf41f583e9033a146c058854700fe33bc6768599091e081c24e83eb07d206741e480a50232017c16382a3048a00dc01c407f9e4e058c13b831b043e0e64169913908d2449c6738f8f054a090c07b904b1d660fb40828401041a04ac85090b5029e156c1d786e300fe0d6c09a912f084e4504206804b22a9014e121824501ee03447cb90410a723c9c75982a505b6412420b82ab06b2087c1cd840121460d74095814f0ab60ebc029839280df1f944a8816b08620ff40b34053a0823a7c0b19139224e33b47bc8f8f054a0d6402990a10806011c85a820109a2107a029d139224e0af40299139224e33b474f82bd041a428485a84d1225e4504213840d22aa0d9c8a7835f173e2e74088835a80a708348a6810c805733b402680530056339c0cd815701f500ae675802b16461b8465c89cd00dd00ae676822900a6013409181cd224e19446428ceb14e6435c179803f08de03dc0158fb9126207ac06d402ba12e3de474f83071f020b6406584350242002c0988ce704863e3c7cb80d703020c6c10f8ceb05a242b41cc83a51e4e3cf42348eb3024e412c1f6840109c610ac6008229020a057485090b509a244bc21b9159070204941bf82bf22aa0da41af835b029601fc82b86db134a19b401587410525014e371805280972cc41df8651229a453c1118b9b10961d8c32f806100960bdc199893912c203fa029cceb1662321453980811336014c113869d0659020660087d116620efc1ff80811b160a7c41f82850f5a133c34e809a81b732ec22a88990519033689c912719da45541b3820106be100c1e1844906b501fe79384691d6608a47bc8f3d1d3e052c03f9056813711bc04d40a39336028c1ab40ada29a11848a7404d99ce33b402680ad19de07fc1f040ad81ee11bc7bc8e9f060e3e0416c80cb086a0484005813119ce090c7c78f97015a060418d84691d6633b40268c0119de16648b091271e7a33ac84b82d1007e087c8568399029233b40268ce701ee33ac8568f791d3e0c1c7c082d9019610d4090800b0262090c7c78f97015a060418d9097043e2cc416881412272458489389510dbe0ba402590d70ca224c41cb825b0446033406d839c82933ee412285591e4e412c17987d117d604141f6815d0802428409590b50292053c86b89cd168a29bc29d844506c2094c35d825715a5074e85a8442819b2fac3e880cd0492037a0a0c1d319dd04fe29e82a081cb1f4449c884901e1007e21e8351003e100c0b0853881b7415c085404d9ef23a7c1838f8119ce3e3c1218f97009a14e47dc87e51976158a06bcf3d061902b674f80d6809b04bc02687d105e63de474f83071f020b6406584350242002c098831b19ce090c7c79161224e33b41148f3d21ae086482b82b701ea03941148f791d3e0c1c7c082d9019610d4090800b02620c6c10c9057056e03d486b8ce7009a33b417982431f1e45848938f3d05a202b40e683df215a425c1cc8351074a1004271842b01b61f4465d856281b73ee406d80d1054a3c9c12090a1216a134489780f7086e109c759828908d245540a583f081cb33ac84c83df06a244e45af8c851802158c110853705c231147dc80d101ee0a948568eb304820e7c234855321420e9485a842109c6156c1d7813f19d60cbc22789ef0dc60bd404f8141099e039429e413fa082076c89c81ff19da166489382c7027e0a1c1f1809106b600cc897842722820a248aa8367229a0d7c231825083b73c9c0a5835b006644bc21391410512)) (q (ReplayFast.packedGroup 6 0xac674800f19da01fc59883bf19ce00545f58651040e0d8c2cc8c010fa2154c1ff81cf058a03844f68941028e08d407c80fb087e027c26a806f04c1000e67685ed040e32e41b18c3f188a310c61d859919d60cbc227838507ba02540178315069a03f407d8b55006a027c26a80e317d6339c1758089087e000411d833f01d2101c56e8ad315e61b040a980b5000602dc04384a8808333b40a282c702f614b40df80f901f600b200dcae10151003e00d8cef0bd6003a019c3d9016d006e1c1800f801e07e46734019826610fa007c00f19da004a007c02b003201140198e9f05b23de400590411f720714007801908d2415c0658f27086a0c040808549008233b4015801919de1664019803f091e095c22f801b19cd01068b0804103963acc07b4041a0821b8c8568ced006e435c1688b311f720efc0208335212d010610f913920ae33a48938ced003e099c1ce90a10a02088c2368047022900de37081a4806733b400c8ceb008100a65a289cd00522a142984029968a27342988a89021d006600c8ced00250066015801906ca339a00cc02b003200fc5398c8519ce006c0078beb0875006e3288b3100da06bc371869d0d4a01842208166803333b4009800f17d610ec82b904119ce090c7dc802b001e0d947938e9f1ef211a46748ceb19da03dc75981cb0a72412482f909905b2032c21a83010a92007c00581c50202087c2a6865102e6435c03585a9190a44e4893854b06e60a44099819500da03ec165843f02be1b8c1948491023a42b415980f3067e08e424a87610ec6013c0608151047e3e3c0ef80550ab2428485a842109c60064048840301de097421180990052036200cd1272272156c676839f06b60e9401b80330032006c897822f087101ae676801319d6003c674802b19da05cc6738beb08760f740ca848f06e60a44140849506820474160404fa29a453c27a84b3173a2e7c101828508ee2504079401d88a214ba007c00f003a33bc01585ed053a01161638cef040e0e2c673404199de081c1f0401d803a33b40158ce9001e33bc2f68beb0ca2081c2cc803f0082194436f890b124207940f58072808301ac8b08bcf032a123c1b983e7004e045c4a080fb02de0fa42178205027a011409b804101ce013a035cced001e33bc2cc85ed040e33a400e90ad05a22cc48208e9f05b23de400580cb1e4e10d41c684692272415c8938fb9060204042a4806b19de17b4103833480d7425c10f86e301ee03e407d83bf1d660eec0e5839302de007c09e80750739013e0e881f4804f2cc432881af0d3a1a94074806a803b33ac676800f19de17b41038334801f17d40158cbb001e0d94673400f801e02fc676802b009e2cc401f8ce703f2005c84b801d22c22f3c5e8806d00d500760279057208233a465d8fb91d3e0b647bc80cb1e4e034c21a83010a92002c0e281011f02003c23684cd1972435c234821f1f1e3e5c00f8083051e3acc07b401796622fac328801d0036005c2d4802700e2250416e80e88107449c8568399074a44e420084e30ab60ebc82b8ce919da01542ac90a1216a13440f4912f01224504213906b008e03341444071803a006c00b85a9046e009c0a384bc809f33b45f5800f003a006c00b8ceb0b52339c0fc8237004e051c3e884bc801f00ac65d800f06ca339a007c02b0ca2003c598804f22c22f3c5e88ce700da06bc352806a809f003c1688cbb1f723c9c65c90d7215a339c598905720823a7c16c8f790196034c21a83010a92002c0e281011f0244e4674912719da1b8c07b83bf0a9a140417980ef0106126c824839920be0e9410683ab04ca1004271855b22b20a248aa9141225e134485a90a301220a9200ac2eb03f200fc5988651017a00540c78297040a0efc03889410ec600460d781670d3a1102007cced005633a45f5865119762d7c6428ceb0b52003c8b08373177a2f446738133052201b407d84bd0dc603e421f815f05e2051c194833f041e03cc5c68761063d003e74f82d91ef2002c8208cbb1f7207140658f27086a0c040809099043e415c2a48cb921ae11a4008800f1f1d004667382430022072c75980f680234264856913920ae33a48938ced003e14e41cf9049009e417c04d90a0801f33a45f58b5f001e0ddc1b987d118022f6a007ccb921ae32ec7dc8ce71886003c07b91271d3e0b647bc800b208207140658f2701a610d418081012132087c8568ce920ae15247c08f97003e0e7c1d2913908d23acc1478055214242d421084e30ab60ebc1218559040e33ac1ee8c8519da1b8c07c80fb087e135419483b5067e08fc04e8b390a9e0c541d08af920d614040488010813b33a46758beb0ca22d7c6428ced0fa201bc2a98941058900461ad9159006607ca007ce9f05b23de4005904119da33a465d8fb9038a032c79384350602040484c821f20ae152465c90d7215a11a489c912701ee3acc0e5801f073e02740158ced001e004426a808919cd027602790a100aa0a3c7c682430a72412482f809b841a100c023822f0181015682b826b084a0152027d0ad227242d4210804e80d72fac0358178811f0c840c681fc80f31f6c49881a1166219445f5807904b6023a01acced19d600d4197844f012a1352047c53d04b101ce0788b3117d61944039815902f207bc5dc8bc30a7a01dc0cc407f8bd201fa01bd139224e) (ReplayFast.packedGroup 6 0xcdc67383e9026610fa008c1e306ea2cc4328893108160ff40d481ed04b6070c0bb80b30ece1d941e3817d02ea0a144cc8989049a07241a48bef0411003e001802b19da339c1b2800c800b33b4675800f19de0f74002400f801e000c02c400f99d633b402f802b000633b4006836519cd00365ff81b70bde19441278beb19ce0064036800100ee075a005c5e7091e0d3a002c5e7091e0f42001c003000a33b409c8ce6800b00ac001800519da33a40918ce701560d92002cced000600ac002848b02b610fa002c02b19d2000c2a8800519da0b248b0800d002229cc0ad83631d3e0b647bc80cb1e4e10d416981cd20ae104c07b8d2b087e002c08183011d660cf40e0836f072a11a40e58023190a00841c99097056e007c10f82752142003c120401199da33a40ad80fb087e05bc0e0400f88d20014676800319d200ac0ad83631e4e00342a88f791d3e1b8c21f8011067a0c9c4a08305077a0e3c0b082fb0ab209ec26984d7051e3e340fc82eb04ba0d2c012826e801710fc21781c0800f19441f7400599da000c0158ce90aa20034598815b000a01a43288ce901f203ec21f821107820cf406a802107aa10bc20a83f8800b00140018ced0272339a002c02b19da001c0bd8beb0ca2065c0068b310016068c14d82a703c2339c04f80050695002e7dc90411d3e00ac0038ce919da05cc86b8469001a000c0ad80f71a5610fc759836f212e003c82b817b00460b647bc80cb1e4e10d4180810b19d2002c1c681010a9203d40e5819522c233b40e68f8f051e01548508274800f00ac009800d19d2001c0554013802600ac0068a730dc6321467381f905d611dc4a08010802700ac1b28ce6801f00ac676800302b603ec0ab8ce6801b33b40158ce9000633ac0ad836f087d000e0158ced0006339c1b2801280070034676802b19d2003c6738015000633bc5f5843a801b33b40158ce9001e339c006801522c2000c67782d11d3e0b647bc80cb1e4e034c21a800b1f02048409881011f1e3e5c12182d32272415c89385f5197232ec86b8fb90a720adc24d90ad07320e94014912719da00ac674800f000633bc65c90d7001a3a7c16c8f7901963c9c069843500163e04090813102023e3c7cb8ce7048632ec7dc8539215a32b42fa801522c207e45af8c8514e60abc234913901ee3acc1478559007200fc00b80e50a0207f459f84188053425c085840109c6114c2ad914d229e2e7c1798379216a428412082a501ee153200ac54b0592124400c400d8052435c0018ced19ce005474f82d91ef2032c79380d3086a3e0409090991f1e090c23490ad001a33b4015800f19d2339c2a582c90266124421f400da2c2004c16c8f790196034c21a800b0262040410f8f811f2e415c7dc853902160034120855901ee0c5a014c00302e633ba00acce9000633bc2fa8ceb001e33b40158cb9215a435c197844f012a3a7c16c8f7901963c9c069843500163e0409081310202426410f8f8f19ce090c234913920ae449c07b8cbb1d6615347dc828f002a15640858241073e42841d290b50842138c2ad802922c202b4229402981f60202011cf791e4e034c7c0811f00290036893839f074a44e4676804d2142100485a8052800700340018b31005619446768207058e0b7c04f81b906ca339a006c00f000633ac00680fa800717ac001401b89320222001c023005200ac6748003000e021436f893100c21f6c3288beb166201e40f681e5003614a40f081910e5e05b4171899b0e722a7456d402399da0edc011833519d500a6674800f0052435c0118ced00563a7c16c8f7901963c9c21a800305a611a489c9057224e3ee407b807f040e0cd408183011d6645846759097215a0e540e582d1043e00b41478f8d048614e4085839d17d600fc2618297009500b682b826b00f6090420785588053000c01b8ce9001e00ac676800319d6081c03f859907ba1384014401196620efc01f865100c20042011cce9001e33b4015800300fe2fac21d4003805e33b410380030dbe242c01182c705be027c2944023805e000c4858daf196a32ac00dc02b166219445f581e503da03c40f081710ece1d944cd8989049a0d24053844b18f6205c17c4003840e33b4015800f0b32000c0a282c702f614b411a81bf004603ec01640038dc600bc7938e9f1ef211a40158ce90bda006c00780f71d66072c676800305a242b4169905705b2032c7dc8103072a081c19a9097043e435c21a830100fe458489c9127006a3e3412185390216012c1ce40359e4e3a7c7bc846901ee3acc0e58fb9006a0a3c1354035805e2cc41df8ced19d2003c2f6800300360b4485682d320ae3a7c16c8f7901963ee47938103072a081c19a9097043e435c21a8301005601fc8b085992272449c062810b04820e742808223006a11b428b8061022e156416b894107d60fa42a6819305d9006e01782d1215a2c4c3708b23077e33b40158ce9001e17b46598ca905a6415c74f82d91ef2032c7dc8f2702060e5421a830100fe4584103800308d244e48938335212e087c673824301ee3acc020808f0036088a020c0411e4e11a47bc8e9f0ab20a3c7c74041839614e415b810b04820e8c20090a103a500d68a684ad00e900be676800319d617b41038334802b3de413b82f2800700ac674800f0bda30c461d8c43187e32ec00180410dc6))) (q (q (ReplayFast.packedGroup 5 0xf5a000c0070006003400c8c4300022fac328893b18762f3c00f828501fa0a2c00ec6a307f5001e0008ce7001a00640018ced1886007411483dd0bda001c1b98cb90239007606e812c801f2fac49d8065001d00060018019001a30fc0008043017614f422c400181ee009467680190006339c00680bb1876310c6188023030e060c20d846f003a012407c843f09aa0844000832906f602ca012cce91386005200ec01d0dc5008e67680190006339c00680bb187630fc6218c3108de1b8c07d80f909aa007402483dd1802008405980bd044e10fc10882d4804300044d1843f02762e0a00ec07d0039007e050808d047d0076675812d0d522cc44c480328037025c045823e801f194449d82b1001d0066676800d0bda0cd40018ceb0171005e05d8ce9138611bc094899f07ad00566748b4f0cda0c8c1f2805103f50036114800d000602e2009c5e719f209a400a400d99ce00341b98ceb07ba179c0018013074e33b405d8173023a001c021805a800f179c0c482c3000d005622882cf0a5d001e0c4828106e60f742f3825f091e12542d98cf9059e001a009cceb001a07dc67640118b1a091a006c00d0ac61f42007c0b70d4606ba006c5eb19d633b41898b6505ce1f42003c5190039000e0018cef040e000c0158ced19de339c00383e9003610fa003ccef0bd6166408b8499092e10fa002c32709220022001c00300b200ac002836519cd00161c18ced0056000c002800717d6270c184836b001a065404940078056001c65d836519cd001e001802b000e2d94676800f090e0032003c003005600146768dd9000e0f4c007cbeb0fa2037a003cb4f17d6093c4e1842d17fe2694642803b001a037c3eb81b3001d0016002800719da04e46734007800e000c02c40079a5600ac00180070026270c0088beb19ce0a4418440138006001c009800319d633b4002802b19ce19b400c836f02d1004e4e18beb0611001e015800706ca339a003c65100262cc40018a73000e004c5398003169e19445988ced000a00ac0ad89c3194a11c45f58353004e06f45558ab5086624e40d586e3087e133c1b789a502d21cb456f4007938600446568ca507ea2fac1a98027000e06f42198939043606ac0d88c5b0506111c064809f0d3a0a6407483cf010e031a009c0031bb22fac00987d101bd004e001802b000a270c5a78ceb19da056c2438bbd19ce19b407d801902be0db4194822b067100160158ced000a33bc2f5820701f203ec1dd84d502de02246734011938625041638027130e11c2002c00500060862007c407034e05d43308a4a800b00ac6768013000a000c0078010802733bc24785e7040e) (ReplayFast.packedGroup 4 0x92006c001000e03e4006800e803719445f581ac802300041c2846707ba0004003836b0a4606241e6801080271b846758a6f1646001c2478c010bd21aa449d87d10026008400d4025927633ac35486e319d6004c0b68446800b001c09981950bde10fc00380050001004e32580248023179c10983b90022004a012c7630e4d001e0038002802b33a40d9827f0029008e0f88024802b00ec02e400799ce008c67680150176001a00accef04260052012c0bb06f9008e05c8cea80430a7c6c58108803733ac354816d02ca0d0c075802104ae006a010c6a9050a02dc39188af02a9007e49d8060803316ec23e80f90765002e0058cee802f321401840159a560cd2007c19d02990036192800c800300040fc8ce6801b0f6c1b84001800600340008b5f19dd00360068ce91386000467780f7002e0052006c00d0ca224ec0008cef0572039402187d117d6041c1c4884d017611bc29e81b3001e2cb40d5801f041611341428cad0d461ad40e383b111ea0d12006cced001a000467780bb08de048c6428189180203ec07c82f1004202cc02b87ad031500360008cef0176001e60081f1027d000614e8003001a006461f8ce7000233b461d8023009211bc60087a7000e2e0a011c0010006003400c8c4319d604b44c3846f01760f5a003c0bb1346)) (q (ReplayFast.packedGroup 3 0x146c00483870926124421f40098012002c673800702e6019c676400b8012116c0098cec8013339c00686e319ce003c677800719d617bc000836b03f230046768599091e005c005845f07d20fac0ce800903ce1f4400f802102da059c19d88bb02a9003600886e3000233bc0118b5f190a001c2f780f9180233b419785a9001a0064000800719da146c07c80fb028a0bc410e401992761f44010865100322a4c079855d00c60a1200cc93b19de2d7c64280070aa60aa41428bb5003a0a2a008c001000e17bc07c81f90b3a0bfc1ee8019053a03ec272826d030a0a04008893b019e006a007cceb14e6319460087d10042) (ReplayFast.packedGroup 2 0x7680030016001c000836b19da00240028ce68017001c000800b19da0fdc004400b80120a7400080070bde33ac07c844f001633a44d28b4f19da005c2d48bff001a33ac000832f000e146c227848f05ea08c40bf400d99de2d7c05d803d002a339c05e829101f606d40af822d0529002e6768001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x890008020000040a000a000000000000000084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x890008020000040a000a000000000000000084000000820000008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x890008020000040a000a000000000000000084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 157, 159, 173, 175, 182, 205, 215, 228, 231, 235] 0x890008020000040a000a000000000000000084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
