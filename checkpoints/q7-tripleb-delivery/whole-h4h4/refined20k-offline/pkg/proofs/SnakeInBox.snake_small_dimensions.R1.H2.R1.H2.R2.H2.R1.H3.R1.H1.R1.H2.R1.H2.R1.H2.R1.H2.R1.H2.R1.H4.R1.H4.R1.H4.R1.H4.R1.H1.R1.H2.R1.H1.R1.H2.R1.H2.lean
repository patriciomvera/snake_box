import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1e6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619431823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc758723e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10e195) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf25dd256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x117197) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d42a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb8d6a236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdbdb024a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbdd742e6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122814)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c66891)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1101a1) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb7d68236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xea1b434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc9d8c240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101df)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19426845)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b859) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d88a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023c4768d1)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758730c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238460881)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10f195) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbc5712e0)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12c828)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234467851)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x120890)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16629c51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1df)) (.fork (leaf 0xea1942a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xee19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x10ea1b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf4de2258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122894)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d197) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66851)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc8589310)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb8569236)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x123896)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x121812)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf3de0258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1181df)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xce595242)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc638a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c309441793e21dc41e5441593de1b3455086ca87eb1d841fa441393e21ab43a94411846227c2116c22d13e1102e42781d6880727d41888a6306190c4618889f487f709a4283423793e2097411b43f7846e27c21f9c9ef0ec21ab41f943f5916e17a430a43f393de158c4ab86cc858b0b1415f81d087e310f4222806708da076a1f6c2150e3219cc33743e3935a26421ecc15103cd0f3e34586f2879b085433986a90cdd0f2e0cc8236878f0e741cc81da878b1a741d643c1932e27e21dec825103e07a21ddc9c113f10ede46588d514090ed645788a714090eb6345866e874f1bf454e86f6874b048409181da871b079c52281e2832327dc42f819110c10e1605381dd09f2263a1bdc317063a076a1bccea31d650aae1558ce286ef0aac67043718556337a1b7c2ab19b90db61558cda84db09b45ff435584da2ff21a9c26d17f50cf61368bf8867709b45fb427384e62fc219cc27317dd0cde1398bec866709cc5f5433184e62fa213bc27717a90cb613b8bd2865709dc5e8432984ee2f3a193c27717990c860058bc486070ab45b74301855a2db217fc2ad16d50bf61568b6885df04345a6428f851e2cf2172c28f16750a961528b2e855f0a945964275963e0abc13a8b1085bb0abc58642db93d61f02166cabf113d0b26053840902250aee2fb875485730d3c0e842b78d0a1bea15ac9f509820a9c18442b399ea33dc154c7bf055227d2155ccd700023362011c11300460462014c9f305e200a417c428193de1b4c53f86d084f72d145a380918b5a02444fb4277979208545e5427397ca1a445f342719802300c137c6a513dd09b65f9822b17e903862f580e113e1042e5da8bb3147a2e22084c109173d002e0058baf173e04440058279055a2ebc0858b5f16de2e0400582ad021a2ebc0858bb1172a2e5c5c48b7d16da0acc5ae411196e628e45ba410b973e2d545168b5680170ad408582ad16e209e45b182ab16a60a3c5a1811104de09c4139827704da002c7588eaf15a5002e0058ae084db09b4577427784f62be2139c277160d09c61398b1684df09bc593411185022cd2085c2ad04f2043414782a5170a2e1c5b98b7516de2d7c5b08b55169e2cf4597810b04ea09c45878b1116162bfc0888afc82172c7c58c810a856b0ab413c810d17322e6c5c482b117022dbc5b082b3969a2d145128b4685632e245b98a3516e90abe1578afb040a2bf2157c27115fd0ab65b2821916cd09e608682ab16a1043615682af04f209d41388b2116462c6c5878b1116162bfc0868afc855f0a9459842ad851e2cfa155c2ab054a0a0459942ab851e2d02152cb2900062caa147cb3704122ce2140c26f04f22c92137c27304de2c52139c27704e62c1213bc27b04ee2bda13dc27b05023abc7568ad08503002c56f427b84da2bb213cc26f04ea2c4a137c27304de2c0a139c27704e62bd213bc27704f23ab47558ace84f3002c56e427784da2baa13ac26f04e22c02137c27304de2bca139c27304ea3aac7548acc84eb002c56d427384da2ba2138c26f15e209c41398ea71d4a2b22139c00b15ad09c61368ae484df09bc1388ea91d4e2b2a138c00b15b109be573826d93d22b8a005c9e515a900260048a7d001509ae0048a7b001509a60048a790015093e0048a77001509260048a730015001e0048a59001500160028a15000d08ae0028a13000d08660028a11000d000e0028a0f000d00060008a0d000508560008a0b000508260008a09000508160008a07000507a64f589e71401076e4f489e513fd075e4f389eb13f907464f289e913f5073e00589e3001106fe00589e1001106f600589df001106de4ed800a8367274400541ab930e002a0d4c98500150686479800a832f1f5c00341958faa001a0c9c7d1000d06463e78006831b1f2c003418b8f92001a0c3c7c7000d06163e2800682ef1e6c001416b8d36001a0b4c697000d059e34a800682cb19ac00141638cd2000a0b0c5d3000d057e2e8800682bb173400341598b26000a0a9c58b000d05062c38006827f1614003413d8b06001a09dc57f000d04e62a880028253153400141118a96000a086c5490005041600385470009040e0038545000904060038543000903f6003853f000903ee003853d000903c60018539000103b60018537000103ae0018535000103a600185330001039e0018531000103660048529001502f60048525001502ee29080088173146c00440b78a32002205ac503001102ce28080088163136400440af89ae0022056c415001102ae2098008812b1044004409385760012045c2b90009021615b800480fb0acc002407b8562001203cc2af000901de156800480eb0aac002407384f60002038c279000101be13b800080db09c4000406b82d60012034c1690009019e0b3800480cb058c002406382c20012030c1410001017e09f8000809f04ec000404b82720002023c0bd0009011605d8004808702e40024041816e001201dc0b5000900de0598004806702c40024031815e0012017c0ad000900b60558004805701d4002402980e60012013c06f000900960368004804701a4002402180ce001200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27da1afc35f13ed0d861b089f686cb0d944fb436386c627da306c20900fd0bc617889f28c17081401a42bd800a0af20b6c22b02d9137612784dc8c130854337430b861627d217cc2f913e50bde17b89f285e70bcc4f946058da627ba301c7fd13e5180636689ee8bff09ac4ec4313862627d2184c30913e917ee4c989f88bf3265c4fc45f5801227722f9c98f13f117c63a989f08bdb26644fc45b7932a27e22cdc99113f1148e11989f0846b08d44f8432b8412166a17fc74f13e10a963a589f08223002429140c9865603245de810b17662ed45df864f173e2e8c5c682a516e603845ba40c98b6e0bfc5cf81110b6e03241528b8f16ee0bf42ba827b05ca0abc2c682dd16122864585411197122e3408882a481932dcc0648b748bd706642efc257047113ce6cd84f31b3917664f8874d154e1d422ebc9f10ec2140a2eac8b10bd20b3216cc2d305b207422e9c9f913861c742a445d181ba035c0e845cf8ac6119a2e6cc310e1230ca2e5c4ab096625b4228436786820f1c1b345c7884207422e2c0090a22148a15bc701056d059e1d381670e0a07a22e0c87b11022812186c9f506120c3414c802b03b516fe4b685bb928a2af22c6c58d16390bfe17f8ba6886710cc73b45b9886639d22dbc2ff175109ee13d8b488aeb15d45ac45b592c62512266c0a704c607720e4c1c51482072225dc4cd0976280a2d9ce5312de39522d8c14b00d6071a2d7cd4b063e35322d6cc7f0e6a32022d3cd9b10e236720bbc1770a51168600281da8b3f32f412d8cba8b3b32346478c7f190231cc52a8c6a8b33352c4138d4c8b2f21f450242f585ea27ca2cac7810e95164e2fb874a8b2327cc17c8a1705e915e64fb83c708db27dc1a083d706c90ec64d389a114090cbe4d689b113ee0a3421e432193ea0b042028546861f0ed444f4301851a13ac21e42ef851211b422042b1814e13dc0ee42ad83d6079212dc78504b627c213cc68f0de509de1d8887113ed09ce2bb857904db0c3c4fa410d8d721acc0eb4109907a20e40eb41079a960cbc6a6400b8b22164c1368273051e2f8c13b830105de002c0868279055a2f145d98bc716e60ac40838b75176a18045a34107969a2d840848b7317662d54083410996de2d745b68b83172a04245d542ef85de2df4190810b17210c06190810b06022e545d6800b178d164e1388c0c8b23303c60f432d84e2302a147c32d0b220bfc5d6828f06022e5a2c8cbc305fe2e9c5cf8bc1176a28fc5d942ff851e2e4c5c882b1054b09d45bc428f84ea0bbc5bf427585fe16442c9828f054a163413a459384f62d2a2c8c57516b5163658c805d1635001e66480071995162e68180051a09162668887fa8b0f375c2078dd48b0b39242598e4a886710cc4fc45839d2609ac74a43039d36002474e430185de2e0c181857504f22d7a177c3010b0609ec17745838aea2d722c0c1ef038a15fe04688b113ed15f64fc842d0af7102c4c7457596aa02a45ab457397662ed432d865503d115be043807e8adb156430a447990ce11e22b4c9f9132e2664427842c8acf08640ed4561853e0b4c13e455d93f220ec29d455b8d0a1be2163c001058e0a0c13e45579c4e11dc7144555879e075a19fc18b030a27dc19f8ac510c50cfe42e89f682cf1bcc0b386f6866b0cfc19a81da8aa71e2434486f28aa313dc2a6854f8a4a027c0ed454d82aa149a2a5cd9b1b3a0e7c44189f68a9327e44c78ac5132d0ae61a682b88a8f27d41bd81db0a8b0144201438f93f227044c74079871201e41c745438d9e27ba2a0c9f50812015c184453f8c9207a229ec19b033a074229cc9f305f200a4222843d011614e229dc9a9133114e603381da8a6f056c0ee4535833a01fa299c7ef0fea075a067c46d08de076a065c0cb019e0742298c9f5061e0c4c50e452f906220cc0f4452d93ee218455988628a570dec179422f845e08e452b87548a53217c4fb452783da0792292c1dd03c6018c290c1ef03b5147e4ab895b051a0bc228dc6570cb2281228cc91f1236246448e81e90ca2194c50245179c4e2484714450f90fe22140f4450786f60c42282c1c31442071a259c4b312b227ca02ec05d0af627d2205c8510815140e4f886a70e461d32280c7e303ad13fe73c84f91cf513b64f8876109d910ce7388e73086626bc4fb44cb8982132a27ec9f10efe1c743a844fb8ec21d32279c87910ea07a2244c781091113b64f8869f0bb61e043a744e389d60d7226dc9231252281226cc30d13e900e601c89f30fcd135e61b8c4a89ab31fc0f98c8089a7192c326847289970a9c18a416390ca27da0acc15902c6075a263c22f13e1130e23e8a02897f1a9c33a866e897339741278e5e896b1d843b8841713e212b6528822e873f366c1cf8d9c8943389c714892f126207a224eca29022d12666b78d82892b378c1248de4890739f424144898ec2176c356842f0ea9121e4fa84c9061909a61348e86890709a47424479908e227a1f6c69d0d160fb2239c9bf13762812238c9ef0db61b9436a423193e208c4527822c88cf1d842ed861688ab26fc3c389dc82d327bc36781690d99114635689448897175c2cd44498bd2227a21cc69f0ee610de38186fa886b389c2388e28886739c42768e7284d33a041348e8288631a3c485442f8e4a1c8c0eb442d8e421c7c0eb44258de62a8437a44238c2a)) (q (ReplayFast.packedGroup 6 0x315c62f44b9897223ba287cd9b0a1e36720afc16302be14a216bc2d705a207423a7c1a5034e07423a6cd8f1ae635ea3a2cce50526339a394cce50522339a235c46b0e5108f6121823d14051d06347896d04f21cf609d86fa8e7718240eb473984ba044a39bcd931b511cd60ba822c827f180409f86048e6725344aa8a048e6325b413c427784ee076a395c9710be91ca62348a0284bf097c50146a18d3a1a840eb471598be31ca386c4b709451bfe2d587690c291bf63b086ea8def037c12b81128de3078452181e28ddf1d74375c69f0ea90e664fb828b07320d92374c17b02fa0ae2310c2a515461882373c1ed02a21ae235ac6b50d62075a372c4550da2157c31146e384aa08e2370c3a70e0e1c0c23946c1883a106c0e840cd869e033436042f785e6297417b46dd8b52191c30c46db848e280a36bc4f90be51b5611f80d3033208e2369c1d10a7a050a368c91d123e07a2367c17513de09bc27d46cd84b6095431046b983ca28bc0f340d18596034435c45c7883e171a365c28504f91b1e06f840107a11b0605280830a4d1afe4fc89a90b351ae601e81790c151abe35788b307d627da357c8b913e50a4614887b113e51aa66d48dab073e363c6b88d7a8d4b0c7c4f9469b9c063872328ce031c2d0dbe6fa8dcb06dd19166d08db486670ccc6c846439aee3642320cd771b1518fe6a88d66800f001c69d463d9a4a34ea2c4cd251a810db61b685888c77321464d4635990a328219dc33b18dd18ce62d8c6e8c57316c63a4629982a30aa138c2711849189e60a8c248b93167c71686511c29167e2c386511c31161e2c3859f0c8a37da2c3c5871c09167e2cf836f0c8637322cfc5970c8236da2cbc58b0c7e368a2c5c3330c7a3632199c3330c7635e2199c2e50c6a35a2172c2b30b3e354a159c0070b1634f2003c2b305ca0ccc0038cec85670acc69342e58b2e0b943198cb28b2f164c3158c9c8b2716143148c868b0b0cec3138c7086770cec2cb8c5c86770cec2c98c4c86770cc419d8c38866309c41988c2684e30c9c1388c16806b003c006820500ae0b1401a4583881e23a225fc2150e4612fa25cc7930b910d564ea89b884eb09d41aa42af84ea2e8c157858517750c9e13a83270b062e92219c4b90865197e25c865e8cb3196432f46999c4a38e234bce231c711a567128e368d27388c71b46879bfa3842341cdfd1c1d1a066e083768cff36646d7467d9b2e36ba33dcd991b5919e66cb8dac8cef35bc6c246739a8e3572338cd491ab919be6a48d5e8cdb0d4c69842ab994e0aaa335cca9055519a663e8c908ccf31ec648466598fa324a331cc5318cd002e0058c4286ab2e8c193427586aa09d45bd435596ee2e3a181ce8b06050ce67448302865b3a2c74742dd9d123a3a064c0c91859002e064800b185d0a3e16e8c188193198c1968355067203241478be08cc70b7460e466185ba306a181ce8d060509a673f8268886739bc219465f9cda10ca2dcce6b0b71197673485b88973391c25c46599c8a12e22c6ce430b19195e720858c8aeb38fc2ba46539c7a15d2328ce010b0f19146f943779ba60dda1b8cdd106e112566e784950b0e377224ac4951bd5191632186451b92161c6ec4645892a379a321cdb30c83367c31fcd890c7b35d431dcd650c6b353c2cfcd390b170acc691435399e60d4a19eccf106790cde67783368b1333ac19942b3800e16242c58ce9056633e22c5c58b1a0d16262c48d14855732e41554329996e0ca217eccb505f90db665882e4800f18cc1b68007195e167c65f4007800e3332319cc990c57320c314cc6d0c4f31642cbcc490b2730d419dcc23066309c4609432797720aba138c58504e20cec1988bdb176e0c9a138c271180916165d0858396ee2e2a13dcb0b04f50de6584827a86070de418185831d310c0e1818ea086f30de42c285831d2d16161818e9e897312e472d85851ca112e625c8e648b1b163472c85851c9d163625c8e628aeb15d472b85851c9915d625c8e6086ef0ddc2c38de086ef12546f7437186e2161c6ef4371892a37b21b7c36f0b0e376a1b7c4951bd10d4e1a9836f056634021b7c58b1a1d0d4e2c48d1c867b0cf41a982b319fd0d4e2c58d0c867b162468d4337866e0cf41598cfc867b162c68543378b123462199c333066e0acc67d43378b163422199c5891a2d0aae15583330b3e331a199c00719a90ca61bb83290b3e3312194c00719a50bf61b882fd0b3e330a17ec00719a10b961b782e50b3e3302172c007199d0b7616e835301922f7c19b42dd84e23022157c2af067a0ccc1948bdc855f09c4603427b85fa15d413d82e5055e0b742c645618cee1c643044143842a05c40ab81428a97366c6ce854b0b2d156e380855a8a7727c43c08592818300042b0407f84120304050807e865f26ac19745358412029403f4527841214d228dc53b13f114660a8852688ab246448d851b0a31112e104844a882f1d8420b400980121152312c46308ca07721e5c9f1047e0f2a1d6c21507590f1610a83c48adf035410480a3068a068c2b746238c2e2a3430e423393e2131c5238232893b127408d451d8e9e27c205fc219017d0d761ae89f684d709ac28e46218ea227c230fc74d13e1170e43189f684fb000413e40a9815227ac2e1461190c227da2c7c0030b1d092612488f68c1f08540a1435b86b6) (q (ReplayFast.packedGroup 6 0x223663f81fd19011a0e3fb87f9085908d64f884c7146e08d2334c9a90bc11996334866518fe320463b8a5518d517864fc859b155e17b2117c22f0c3d0dde1bb85e0866f0ddc34142fd85fa0cda343c0c9188117862f08686892b17847064353892a36846dd433d867a1ca41a98d328f7f0cf469745e5867a34b224ac4950bc90dc66df83708ee3038c44646e38ee227ba16cc2d903a2171c41243498bb61efa069c515047e034c0ba86e285430b441a482a08f571eac4fc46cb93f226a44c84527868a029404385268547106c15186ca8fff13bc4db43cd81e20f32142c4810ffd030620f8343050a03021f3c1a701c60d3c29a42af87ce0aba310c62113e10bde17b89f28c53198431448ad9162177444f411981360462455c6910d1e095c0f348a98ff21fdc0eb483d938217b208dc11b146e0452258c25d107912be25884af140516de4d685b6815f02bc50148a78e2e166a452c4b7098a223a451c9a913f122862f4889d8efa1c7437e489b9b7a0dc244cc173112b0164305488f848208ec501488d81ca0742444c5630aca0bc2443c83713f1220e12a815703cd22060c681e890f71e7417c487984ae0e323a0c7b70e8207a21e6c0eb01ce1c441e6487781aa036c0e848758aca1802340c6810d0521ce06587fc838b22c444f411d8232287408e4031805a00c40e248719b4a21b62f28db9092921ae00d80130196026c37840478082011c0e24867806e010c0e248658036004c12b852490c7186453f861a8ed71c143b548618efe1d5242fc6af116222dc4fb835b051a27ca0b5c16b03d121765da8bb3025d20e601b883890ab26cc2ff484d93ea16644f9484b9a9629b46a646458c8a0dba424c9f105fe187c12d8aad03c514063f48500908b145c70d88419bfe381a41ec05b022920e602181c2906727c41528a910be120c612b8118810b02140ed403b838200ec0e345bd98e63222290ce330cad0b3e4d685bc819707b4290400d82fa0034167803d019520b64f984ab05120b3c01e82f0905727d416182b4904f27d41368a6109b1209614f83430d95208e4e0851a9043095c0f884f1014e078a40fc0db0c15032e0e880cb0c15207645b85630c2d14de27b85368987389c7148557098514ae4f984ab0a551ffe23f81db125e1ffa40dc6af113d20662f08e0a902f1f8c3f4842e902b0be417a85650d5e1852409ca5b06c120460898a310229203e14c81da901b0a2c0ed480b80b6121a404c2a9054e201e48a8a9d121d2016028849c90070b34298480180060ea40ed452b93e60b0c29547ff800607a229cc9f3051a14e23fec1e5145207823f7c7f90fdd1fd63fc87ef8fee10ba3f0c25b0efa029c0ee43f58ac60fd23edc0a7022900be08b802f02251f6669a89f51aaa355c2cc8d210c791f5e4e185f2894b129438647d588121f4e05383888a7f191c29f456993f2270c2b4428793e60a1c17c47d18f021bba3e7c4ab06011f364fc89c3131d1f2e4fb87cb06b51e964fb808f0f4a13ac3e5ca6f06b91f2611581e88e0327dc4d687008f8f27c42f485d88b3f1e446f8827b0e520de42cf46818f221a021b7cdf10f220dba329c5b30ca5161e1bc8df10f2209ec39485871c3912563c884948cc30de4330436d8e520db219bc729066d0cf6394833c8cdb1ca4336428f86f20a3a064c37901910ace1bc872904f60aca003c27b06f21ca4003433b86f209ec19d458586f209ec2c2458b84f61ca41bc858a85cb09ec1bc872905ca359a138c27b06f209c22c9c27b06f2164c64d433186f209ec198432786f209ec193410b86f209ec08546638016198a199c3790e5209ec19946598b661962219c5b30865197e2d9865e8b1b16cc2c646578b66195a343cdf10d0d1a0e6f8868286e31e441b843778f22370c1bb45e59be237e22f0cdf11bf50a4e2f085e503ad0a46148829313ed1f160ad860e879727c412b83ca8f83074415c82a307111efe3af87ae8f7b05bc0b981d08b2b16544f847b593e208d451d83f68f6705ec0be81d08f63135464647af8f021adc3aa47ab935217ea2dec8b10b791ea64f9803d05ed0eae63f820119010e8e1d183ab14051e9e4b689448f4b27dc04784eb06b51d2e5da864f176509d64fb8d73073e09d227ec9f10e3a27c427e877f15461d2a3d1c9f102ea095411a47a193e2095c06285228f3f09ec1bc83310b9a135a3cec3190636280a3cdc37b05360c4a1acc29106b2024429447999a6e27d46ac8d5b0f2f16bc69f87959a3e34a23c9cd551aae16bc68f863c8f1b16cc71084e50d32197c32b878784d21974241878c8e8b1f6c3f081d680170de4607878700150de65eb814d17b109ee4f7827b0aca0de2394c7290e8a27da3c8cdc702a637123c6ce9106051e1e14780c88f0b1304251404d809a00e430547799386266a0c6c18d12250f360eb868d07991dd6325864d14091c064fb82910b7b16ac294444b8b7a112a1f5c25d04610a8614282a104f9054e0a988c907d627ca0a9c8c513ed05060a981410c251bd638086850de906360c6890a8edb0c940ed473593e2095439a476b8e0207a2272ce331c6a10d47098e1a855f12c4272826a84eb35ec6c78da4821709d408582ae8ecb35543adcd291a7d0ebe6cd83af1b3911ae23584448eaf1a14489816b0df51d4e7038e1a8e7b09e4347873c8e1730c43858c328ea3) (ReplayFast.packedGroup 6 0x1f9c3fc87f70d0627cc21789f1046a03bc410823b048202543ce856501e62052117c9f90bb2124c247848d09221214262870d13de1a8c3f3883b0d7e08642d4822f13861522117c9f31042029c36b822f11e60dec40a46bf93f21f9c49a85d90926123c2468491090a1e144f786a312da1afc3bc89c30d1e0d1c0c6887512251afe41d848d0922121449a89ef0d4626044f980a70dae1afc43288f3087a0dec0a686d890eb053409f46d990ea0bd2300c2570461131e36c876a81e7056430040ef847e131c07980ee91c710bc3d748b98abe1924311487f90760b32077c0ef05e11a2638f86098d12182241ac8890c29059e15b81e90ad6059a414c53f0c4520063428931117108f64f886ad0c3d08be30f89f30b22031418c823d045d1de641d86830ef104f609e861880f301e429247659a6e27d44f98d210b5e1d923d8c8b10c291e1e2c687868f4727c40cc87a28f3f0ebc0ed83a99b360ea46ce47939a6e27d46958d3f0f251e4647185f48f1b366c6ce83af1002143a225c5a50895146e27c851a840323ac35c41fd98fe07f46404049840225dc30c403980720122394c927125a2812343c82903d119761cf8d708b932ecc42e887f03b5165e7098e1b11ed02be32e8482812b0bc417a8095015d0de6262879c86df20d446b88ac868f13bc4d4843c84f70d1c4a387b10d0e0dbc394827b06f2165c6da44ff89fe1e322d9c7b1128e1e7a2cfc7b1128e0d1c343859e8aeb0d1c3d889470d0e16cc1bc8df10f221ca413d85c90ae9161e1a387b1128e1a1c2c3463f868e18fa33bc3470ced12661a38498800f251c3d880068677251c3d8833a8b0b251c3d885848b170d1c3d889470d0e162a138c94704e1164e4a387b10b250cc64a383308217251c08544d78f62135a331c7b10cc5002e3d8800b18a631a2199c3470f62251c343833284d313fc134448389fe120a4c5c3471ad5261e3d88c50930b1ec46274983868e35b24c0c4ef0b3525fe365843c81170be4014808b019525f639187250a650126024860a90f71f2443d4979813604524bbc15305e1094e129812b0231053e0a7860e85cb17a43aa42b38f620d1c4a382b30c7e25bc172478789fe197c3c3497593f220ec35f48f5919e23d231ac63505f925c634886f2810b01140158084880f101c08845b793f220ec2db4507928a2af43f8850713e525be69a884b1a6d167663c859c877b0ef429789f509820b5415383fd0625202e40589f492d7255c22842018c322a0430e41fd840207f40ed47b1988a067c623444598d631dc3d84441888a290422049678d221ae24b2c0cb03911b7e14185d08db31b6436f818c8fe7206470f47ed8fda1fcc0eb496392b20bc21f4c9f104ae21dc29142fb87d20bea4adc63b06d914ae4f981db007e14aa4acc56513dd254e161879d140612dc189494f80ca01ac35c4393851a0be217dc03f05f50e463208644832b0e445178392830f061c0ca8806832f062c0cb88068f4b0fa43d2472b91ba1caa4a5c9f50812016c4a442ff8bd20bfa4a4c9f509920b0c18441438292050a0f3c0cb03cd0c9e193894796e62dd40704193830a064c403469d814e1a723f5c5e51a851d2e3f287eb03ad0e260e880a5071107e61bd81f90f390c9e193810b0e962e7a17fc76105fd250e371873f04691af635e86089173244455b891290ff009c01582f4901b009401082f48f4b27dc14687a485df0a241778a4108891f261e988b887e30ea443f87c88517076c14583f08fa713dc3e942bd901a0f1c15e81da92830a9c27b87d4857b033c15e43359a960cd46a6493f814e24aa49ec2fd1912327a49dc05f03b924ae1c48a6f071524a613a886c924b27c412b81990f690b3e16789f680830d74020836485fb1a1c17e436d8d0e0db2194c687065119ae343866a85571a1c15542b38d0e0aca003c687000d0b9634382e49247270c462491b93ee02444d685288f931f240ed4297852e09f248cc5c70956128a48bc9f104aa08b202ac0dd00aa182a418c0a7106124561eb834107a12426205821505b1241e46085630c290f8e4fc883b07c51ce602d873891f727e442385f291f3052c2378442905f169c6c34751991a16742d68750838313ac0e04605907627da0b5cd4b105e353209fc13f02d61812226c44d1c2523de7178e310a2e37fc32848e19c4e38a449888e08edb352c6a681070ed923d63ac876314090ede3818707076d1f4638b87d091e7095c0f1806303b923c60f681c680cf019c22245718ae222ca34ec25703b919d607380eb0d3a19d4344873a91df010c0f148ed81362192475c1f103d6280a3fec09b023905560f681550ff909b64fa8313143a09b238cc7190e36075a474cd4b0a5e3532473c9f5099e016c18448e592da12144a248bd93f222f42f948af915e29fc36e46698cd227e2343ccad0dc632aa064c687019220fc61440c9819230fa41fcc311866292c61043479ac635841a3883f13ed238671382851c51237e27785f891b727c435b883291b327d402d840506110cae2d2832a91a7076c065808d008f219c0238031017d23462008022895b27cc1eb828d005110464f884ad082123362ed8754919336946d385a71b0e1902463c96d08492316347896d121522f61a3883b13ed22e61ed8a02916b052c21d48b38f1209e2457c5a90c8e186a334c83b0cd1)))) (q (q (ReplayFast.packedGroup 6 0x1bdc2eb80dd02861b7a099c9791395037606e84c900b60c5413189f3120e23042b185a50c2e1d144bc813300da076c0a285d083b313240ec8a5d104613b20ecc9f903b21c9439189d483b31ab42e741d583aa07640e345cf93f20a4426489e50b3626944cf89eb1046034c2598a5d0a9227cc3b088c10ac626fc2a185cf13d2180a4f5c7610be127a60d587748287066c0a149e783a214f40a149e5907627e2068c0cd01a2074230fc7610c3d1d164f988d90e8923363b088cc93c714140e18091120d208e0ba8822917f176c2f886cf10471454251461f8526187a2c0c25b04aa16022dec8bf0b791bb6207840508911b4e4fc8837104516f64d285fe8b031d842ed851c8a63128c0ba823c82f316ac1fa417182f205c20ffc9370dda242a0fdc1ff03f6076a294c05b04c61afa0a2c1450da50e0e37284550b52218a023c089008d05660ac852886fb1abc2c089d30a550dae1c1837d06110da61b4836b061101ee0a581da80eb01d403d853085fb317c2de82fc93c318a42e689b2862b01d403d83148ffb04843fe49d383da274a35fc4090d7d277e4ec854e93bb233c18749db8d5a17dc3b085d711521c942f849d980a6275e18e882682e305c40e849d593e61d2a4e9c14b0a09034602c80d093a30ff41e845f18c3e2a542f8475f8ebe273e2f4861e8653322419449cd8076076a4e5c13303b527266ac86768b5b256c2d681f88b33166469042db831a0b6a4dbc83b13f10b46168827c91ab27d469b85af136d1e2e3be86b7139117d646a89cb0f1617d204bc09703a1249e69489268317139c0c5432d865a0c0a4e4c75f05c90dc66d28370938f09d41b8473b8f7e350a35ac6b50e7518ee2d4863a8b7334dc4fa8d2b0b7234fc68f85af135d0ce6347818c85bb0b7419c49bb93e21c5c3af87c68acf21dc2b3498780ba1be24c2c10b0c4d260e6ac88c292ef0dbc5cf42ad84960ab24a9ce091c3638d432b8433065a0c0c4b88653086a38ba38fcd1f0b7119d62d285008cd719ac065897703b519ae0498299071518f66ca8da88b7316244d785b90b3234dc31e41f998ae161426a895a83ef07e40fb879c8023006c04d8524801f03c438f8674801b0044007800c867b19ac19e42ab85560cf2336c66b0cd9250e155866c865b09a419642dd84d20b7233bc9830ced23964c18d809187260c6bf40c98192261a194cca506511cae61e89848db3254c4fa40d38332034a226c44d1c25030e06186d88cbb1e3c395436d833e250a1a1c4b311c90a8620d82a085470d0c15142db85520b6a13ac65d04e90cee19d836c910321b43218da4900b048c402407f810601fa300c9cd0c011ca63948e28822f01440998116812f025c4404855918621522c9c59306d9264604680be931726447134979825e25e20f2c0cb03c918d66448634918b037c2f5486f91ae227a3abc5e30bce075a300c7570c01158634585608f231e3c3c8463b90de170a26bc4d70c550cee19d84d50c75120e32b848290971a1c32145fd939a1eec46245b99aae262a05bc5fd115102ce05b80b31405160e5da81331765120e219865304d216e419684830605159e12e82388427084c1524137826a04da0dbc84b06d905767138e290942120423f8566800f15cc00340a982ba02a20d0c1a1036e18b42c149b9892a387a30ac9590c29212e4bf863a8d0f34844f989f51a6e16bc0c2416b9a9635340b58686827b04f430a428592620a123ecc98b10961f624dbcd3f135d26d6651832888b302341b3444d889a116422049b3987626121c4c2b907110a1e18b828693631e3432249af9aaa262a4d3c26305912686044837a933727e44e1842d0a91265e31384d6879727c406283ca932b29340ef49938336055c26649918db638a2419c71d1065263e26b8c60931b0aa448548ff91fe23f4294497f89ae18ca4bec4d30c4525de03281e087e3366c6ce83af07e125c62dc8482910b34ac69f43f1910a0fc22aac10d0aa9251e4b881e0925b18cc4ad49279a7e363c47bcd55131635ea192cd4b064a35323c9c79313152326239899a8e7b1cf406b48a793ea0a6418b831085fb327c17e48818102183243fc0a711e521ee4fc89c30d06152243ac4b3128920564fc871907c504de09b8a028133020404c860c9023139c5014779933e17b213ec29f04f91d964f982c110f51d063b2898a81af1d5c44040a381ae028c08946db88fe12040ed43eb93e2037c1f54245848a1b6a386c25b0efa1f8452680a703bd19766be8d8f119219746d246d9807a00d235fc0a7102118fe062823f0bd5001e00382b30c7e183e2d78d1e83170f7c13541858c7a18fa0b1c18b030a058a300c9cd0e8223122ecc9f9135a229a2b2c4e10f39025604a85650bd227c22b2c199012a17a42478493012a038412b822c812b22c404a427b84f6162c6c385a70c891246373854e891b026c0ed4485937617b204ac095090a27bc3b0819913e112164f780950ec21b8c249848f046908be0a4860e81df095c06f822c812b02540cf81990bb102564f7809513f221fc077848f0bb2037c41d848d090a124c117889d04ae08c2117c5d901be029c12b85eb0dae078c4c081ad12fd03ce04e86d710c903be04a89f910fe124c247897d13e2037c3004095812a067c0cc85d8812b27d411789f5098a27bc35189f9090a1244249848f126a) (ReplayFast.packedGroup 6 0x1f5e4fc89c30af91ede3db88068f471e8c4fc471f8e3e27ca3e6c4ab00511e8e21687cc80c3018449d41ff83fe27e23d0c7f90fee037c4f886ad080e10bc4fc478792da25123bfc37b0ec50b8617089f88ec727d41888a1f062517fe3b785fe8ea31b8c3b085228e8b27c43c0842f11b51ce67178e670f0d1ca637187a284ef36741d782768e2320cc4f846a5811a070a267c2570e9e08b21b0c08d073a0d82185c9f5099e016c18588e6831f07443de8059031d0e4e4f984ab072513fe73384950da6210427f452f81f603f429786a48dbf30844f78c0f0b9a265a367c6af116e0be21e0c9f90e26270c1e043ad8e460eb2366cda710d90a5613684d900a2015c0ed829503a119d60aa85468c5b27d40aa81db06f60a6c1364621907622b230ac83b0ba90b3e4fb883b059d165e1ae82f101221852241ce131c12386c2cb8e3509050c2e532830a8c2725b44a2460d83a20b1430646098e221822306c7bd1129173e4fb881306bd046e62f844518f21d42019c6910d1e0772016c02d0236011401b835e805b00b4019835e8b731774437459580ba15dc15a459393f220ec2cd4509880a037c39c44a798d6164a237c7291c4d0fce2e389e680ef16a403b432593f2102c2cd42d1810e18320e9c5cd13dd07360e981cd022509164fc871d0fad07fe38e85f2835727e4423838e81a727e44e088fa819b14342898a02817327c411f81990f41005e0098015002e0c8201dc7fb13f200ec41d825080ef23042b18612807727e401d84c9019a20ec069805b0bd2098c0ff841f084229d42e986bf0ec222c42ea86ed00ee202c05c876100b627e4253850310ee269a05cc9f3063a032c4d380a710ee0454122819f0dce06ac1bd813309e213d409580370c461e7405c81c8848b1d8411e41ff93f2034c2f4805b019a20ec2648143116217543768309134e0a7c43b86ad080e175c39288a8828b052c237843e81a71ab406689f9107613240698325116217542048581028a27cc0ff81990fee06ac3fc81d883ff27e44ed41d9885e1b5a0a2c4490ec217dc40e88170c5a2332069c0cd13f220ec01d87e713e612ac12285910ba6034c0cf87e713e600ec2558591063a0c5c2e982450632051420340d3863a0c6418b80d3028b066412a81d881a705140ec40cd819a016c01d80d305a2269c0a185d081a7107c0ff40cd819a27e439287231151034627083fa819b03342dc86ad0a920ff42e984f90ec21b344f984c90be206640d587f0819b034c35680cd13f203442a487610b72158c3118421083e241c41d859b134a134c4ae89810d9e02442f8819907ce1dc41f9806d0b8e0534002804d0196278a068c9f901a21c9439188a889531a4448841ab8dce05a44ef40d393f21c94391874a81a31d8426480d113f213242dc80cd0ec2152448385631182255c31181fb09a620ec2cd88590d5a22fc25585430356180a068c9f309561ab445f40cd8952107c21080d1095227e406685c7040a034c21787e281a716e406987810c41034606889f2895300ec0a184a913e60b4406844a981a6050c2dc89f900761ab416880cd03a208143f2842f0b29011e4e98046848f1e0437e418b89521424123818a8b7b052c29e843a8b7303842fb805b134d02e605c88888acb1a1c320406780ce10f203bc077101514f60348065031d14c626c807780ee0c22253c67507e9101e3b089ce87c717a4367437d93e616440ef85050392052c4d043258efe1c7446643158a7e218a170c42f0b350b461a682d082d30c5c0b44265893219e212fc95f10a909362d28862848b129c18d859083bf0c5c18e81de83f71d8c2de41f7849a097a0efc1fb03ed05a614c8312820f26bc2dc8325020e07f44ad406d8bb61d840b48761105100ee3fd89f9099201b4037803b00b6102418a8245107602040ef8421085210ac2e980a704c6269c08a80e110ee17544ec8265033e1b9c41c81da83bf27e441d840900b627cc2e98529014e098c4d3811501c21d8440e881702661b5c0ef42658ec208f20efc15103da077a122c03b00da01bc0ffc05b084217444d3408193f21c5c1f1403b8ba601b44fc81ff107617641228081085210ac14485d5007502064fc89da807709540cc86e709922764040854f03b60c6c18c84f509e2223c01d42458fce27ca0ffc5d300da01bc4fc84c9084210a4215883b04a207fc14484ed02ea095428a81990ee208e4373823b04821fc404089d90a9e13d4278879c83ff27cc3f340818992276441380cb03b601640e180810b8d037606581c281470ff402d80a704c6174408f407589ea101a036c9f90992028c41d806d014617dc4fc883b099203743b085d500ea276406581ff00b2050c14186ad03a214f410480a5048a1c8c45442458eaa1dfc36b86f083ff132406e89f9014620ec2ea89d900ea1024413830910560b8415486ad0b0207fc3918725115107fe26486ad0ec217dc29885f10eaa08943bf824503fd01b602d8409134e1d842ea85e9061201b40a188770a06099439288a884cb1d843e3425193f21c5c4d6859a848b1b9c27c854e83b3032c37381db0a9e022427a84f1048a07220a2c5f704b60994128851d0dc605142738564828b17dc26489d3008e276416687dd06f9011e065804703b503763f389f281470ff40ec852900b6269c13180a3014e04543b080e113f2)) (q (ReplayFast.packedGroup 6 0x207612b80a703c5022600d8013047e032c044819903911ff606282570ff91f6646a87d9135d1de60f7839d117d1d164fa83230625025e15c8096804b0094015849c8e4303842f4822c8c1f067c12d872d0a9d112e390844a89c727dc04384e28c0f0b0c0ba8346885b1c8c3c088cc86c727141aec42d0be502ce070805f0549020e04880830c3102b61ae8363015a02ca230cd9b10fa36720eec9ef12a20a020c1c46103b905ce69b89f50cde19cc30785e482470ebc1d4854682230a240ed40c784ce044205cc12300a2047a03fc9f910520c9c5c487f90c0e0a3c3fb874513de095c3f889f5080a1fec06387610b9a105c4d980b918520f24610807f00b605cc0b7818303a20a7c18446078c0e27ba169c9f5053e0b4a303c829064e2e2430387670ec21dbc1e586a313f216fc49d89f3129a1e941ec883b11ba233c39984730ef11f8645389f285a70b4c184453b8a7627c22f1cc210b9a178a3eac7690ec2315c64b87cd823626d22eac515136e17523d8c5e90f6115ee27c85f2879b270c38983cd0af51f06009801b11a51b7e21782468ce30f1c40e81da832b1b7c3194073853e01cc0ca444789f2111a337c66f0ce225bc6a1479980b613241844627864e189a3bfc96d0d6e21d229dc6b70a75178e61489b2849b22c42f1824c8e5f042c2ee8b9e8e0b1cb439786f284f3109413c8966886f1dec21b46ed89d6274a375c77d0dd50e164d583848a6f27d400d801d0a6d1b3e37889468d7b092c12c8a0281a3036447580d08d0b100441846538f9a27ca177c2ef0195056e161815a8c3b1c142c745f998ee32322e7c6df1259169618887fa8b270ff40b4453787fa01ba26fc7f9064912e61cf89f6838b20ec0e2444992a211421ecc83b07b1111e4e1869c87b322c444f43c58a6e1f021d9c91f0d0a24421c2c4f90bf10d6e46089f8843734dc3df8d430cde1e6424c88c31b2619fc34086931b52226c40c8e1f1c66195c21982dd12e2194c7178e1b1c0e21b46d2821b1b1d0d5e1a184d8865f1d8435682e4806300c443384b0859f27e439180d2844727e439281aa843734a4107c8d51af5017e02f89f883f707b41ec405f80be211c0fd838e80bf017c4fc87250e4622a20fdc7250e4622a20e0c14b11e101c62b1876103f625f2037c9f505821dfa031c96d12d627ca02fc0630446086c070820f018a27e44f787f70ff2017c3fc87f10d5a1d843f389f300e601bc038896d07321fec4fa840913f21f540ca84f90dae21bc46f8549111627dc2cb8357078a0fb40e0405f90ee085402f87d708160e120e0c14d0381091635688cc844f0a441468289059e27320e3c9f7078e173a0a7c4ef0b35018e3fd814f13ee13ac06a80db029e27dc3f889f500c620940e8415b89561e12031c7e713e6053c4fb89f913de0ecc3b086ad0fe227d4111821b01c211240ad86af041e088c113814f13f21fc44f789f707661f9c22489f313ea1f2c03183170d9e0e4c259893a80c7018c4fc871713e609142cd85f309f21a74025835b065d018e0468149045e071c03181db06b600a20adc6ed12f21d54223815b0efa0ac2223c1ab048a17cc27c80a70d3a24ac348804b0552172c4b6843d088e24844884449842a214445443b3851a27cc3f34399896612ac4a2435b8b9627ca0eac22f029207521a3c4ab0992128a195c8470b710a5e4fb84df07660d6a14ac2f902a60a52024c61d00910a5617a89590b22185a13fc9f706820e620d0c27f052d053e4f780e113f20314458883b029e037c4bc8449081e18544fa80d50ec2088c34f889d014e1d543f389f3015217cc45484f9042a164c3f088f310ca21dc348837b052a0a0c35e814d06860d1a054c32b0b4a21a443181a1097202a24bcc7250e4622a20a7c9f90ff21fdc2444147828e053a3e2c1490f890f8e0ba83e313e11a6615482a7124513ee4f886ad09f5120e34c848292d320ec36547a58f4a27da4b1c78104b60b2213ec28304f909b600d801d13ea0b0c1bd829b098209b24b0c14d0829257e27784eb13ee20ec2cd495d8ad61c141d349538fe21f9c69b8d210fd5218638e8860902b1fdc3fc881492771a8c279c96d128909ae351896d1289090e121826a84ef13cc0018276920f0b2c41145c5881a171247dc0a703cd239e5da813317651e6e3cd81da91b700ec4f7481b87ae206a1b0c9f706820d82464c99503b923064e08817155617ca45fc09f13211d26070874907ed22de0cc89d2879727c405c8a490795184e3518612817f04bc05f409380fa024c21d489593e60b2c256461d92b21872437c6d7081627e21ffc3ff02212166277832490ab006c00981990aa11b7e19386de8d4b13ac35245b38b6627ba420c8f914ba051241ec9f30586258a419c0c9181e0a3a14ac29513e901b603689ee8267193c09944cf899e27c2083c10713e9187e30f89f090571c5c1a447298ec21ca21b0c36113ed05a60b489f4848f176c1234407880e27c23afc75f13e11e2e4ec89f48c7718ec4fb46b18e1e1e2a241c953090517c64cc89f8875b1ac41d641fb92c207ea0a1c4210285097e3b7825e833b17c44f8407f833a01fa13bc2771b3520a64f089ee903b02342e74817907a27e20c0c69103021be2004c8dd12d200220ecc40b03b10ec61d888c88d871b0c37c4813862600941844807814e23423f1c7a113dd) (q (ReplayFast.packedGroup 6 0x1dc42ee88630c9a192c324829b13ee22bc0c6825504b627e441d84190dc6080c0d7842312da25640cb89f70c16017437a81e90322064c4d286a30dc1065e2e380a5032e1a8c0b341bb8c9a192c12a82590496096c0a989f70a2a06ec35d87b302ce08240528191067e064c0cb89a5137e07c426984db049e24443e4868b0a0227ca0ddc411048e04d4038419793ee064419f8193134a13e44e189bf09b612a40f0414f85aa01dc4fc829b13ee20ec1fe84b70fbe1cfc3a587e5029e17bc471418d81fe107c210877100ee054c4fc829b13ee145420c85dd115e055c24d822c82af02444fb883b0076091c09a896d00e104d60c88989032501de20f84210ee20a6c4fb85150396095c3a785c707ce01dc04081bb0a4501de12b8515083e10843b881cb0e9e0ff416a82b907a21a142e383e701ee1d4405581530122029c37b805d02ae20944fc829b13ee20ec20c8187032e1aec2458075026a095c03a83e7006e024405389f713f20ff40da81b9035e22ac03b8973031a13e4278888f0e7e076c115819302821954177418d814e27dc1fe81e313860bbc32d865503261dac0f483a704561cb40ed87ab069901de1f381af006e27e413c86f9044e1c2427c84f11226063444786db0ed6137432a831b00ee27ca113c1e313861cb42a441358a4622841fa85e90f6220844f9808312b20f6c09a879d05ea10ac21481c1044d065e3a78257014e27e4267823912da1a7c45081af04f2078c3a186d6828307a43b5855f0282196c2c74193832e064c2e1434d8532024c1ca42ef90c6225a14dc51507fa0b5414d89150fc50a6e3f389f283970ff405380570ded06b616a84c91045061e25587e713e501c63c0869f02cd01b64fb85a913de27cc2b185db0d3e0adc03685430f5a1c1c3018071077a061a0cec25b0f0208b20bfc199019608fc282891b039505c60be804c82af102412b8877004505460cf8848821327d418c83f9062503e614d845f08b621ca075c0eb01da1c9430f40c383de033c17740a384b6095c28e406389c2204202ac419088100e64fb81090a5900ae1318039033e00ac1a6834f13e21ef41e487da809f262c09684c2805727bc015834113ee098c01c819f13f2174c37387230e4a0d3402d840900761fec299804f068227dc13185d30dce264c0ab837f12da1ae44b581ef00de27ca027c2b90ba2028c02a804f059210244ac80c3114e04cc2ed84170c45013e3a589f280570d044fb82630072067c4fc85d30dce1c8c392834f069a016c204817113de14cc3fd804f0dce14cc031837f06120c444b6817f005625ac3f088fa80c71334435817f0619013e051804f13261ae41bf81ef00de018a01cc3eb069e0d3402d80390f7a27c416489ef0d5a1d840ce403987d627e41a884090d9603e42bd83c3117a166c1c789c309de029c4c988c90572054401c81ad07d603e41e189f9117a270c1a8857b068227dc4c982b900aa029c02d8409023e0b241d080c313e61f9a1d0c5db0c9e2564311841713dd06b64f889250332144c11d80f303c620842a7866b0fce06b414c807d13e610ec1c583a1095d0fae1a089f7069a037c2e889f10ba622f427c899281f30d044fb834f00b610241f585d3117a13e405382c91326047c16b82b900aa193c45880f912b2119c4f746cb868227dc1a886ca8427067c12d8212864f0c9c4d9872b107e189a3edc9f101be0974116437d807e0bda121c089047e27cc12188b706fa0dec14482f7007e011a3e6c95b03a625fa1aec9c306b91d7621d847b111d1d1626b84d512791cfe4fa82990e89164e13187da8adb27d4160859285270a4c3b0856c8b8317043b5440d8c4e25fa063c40d018d199e2218a5d087d198e63584d518e60ca20a7c23f03321d7439f814f008d03c607889b30e5620fc4c246618cc6199a155c62b0cc2199422282aa8f8b356c46147c19ab6239233bcd5b0ced1efe6ac88e48cdf1efc33747af8f7e35122f2c5e50cdd1e6e4198c628f3320cc632400b9066002a064c0c918c519860648c648c57032400545b38b6618aa319c5b30c6518a62d98c60864f0c9c314410b864e1982078c10b0c51034607380f101d625b42aa40978ba2025a05ec0bd01a11dce28a86e913a119c633889f68eab1e6c4fa42e785be0b9a216c6a708590d8e1b189f8868f0b0c1a347498d3e1dcc3ac8754879f1adc1e745c5814e21e215fc0190f81066e0cd87c4850f0a1c4f9427d857e09f2130c2610b891cbe0cf87488e3b25a44fc4107820e1d02225c843089517fe4aa88bb0bfd199e3328666855726d415546678f9a0aaa2fcc10b0cc10d2663584d50bf101fe3cc8c0f051e03241a48799181e0a3c064800b10d2315c63186650cda046c414810b0e5e2e7c03f89f90e3a1eba1a4cc6b0cce13543368c8d18ee318c6328c571052042c5cf89f90e2e0d22387c75d0e1e17a437548698d621e622c8c2890b211e66607828f0192002c64b89430cce19946318c570ff227bc1e689f88ccf31ac00584d50ccd1c4627785f08df700940ed4585929e26c2253c585094d0f3e3be871085cf0dec173806682770f3c34586fb0276035a25fc68b097d16d610c898a8b5b1e644fa44a78b5a129a2d0c94d0b69167e42e85830b4215ca2c3c5870b3e38c2432c42513dd20c64f78c0f0b9a09ea412c05b134d01f614c807d0715) (ReplayFast.packedGroup 6 0x87402f82c900ba209403b80c1044a29243a187470a4e07442e3822f0d2225b4379403d93f227bc01e400180be000403881a514a2069c4fc808113ee0b64415807780ae0b22021c9f90e2e06ac05384090e1e0fb43fc886f103a23cc4958043101d01c6000807d00be00040388077084205ec117804b13f227bc38b805f0e1e17ac0d8881d0fce0e143e789f280fb02044fb4077810227dc00682d880e327bc00089f90e2e017c2f486ef12c6015a036c9f3062e1642000c9ef13f2000421682470e4a22a2000c00113f201b44fb8615107610243fd87e713e601dc4fc805f13de228412b80a70046066424987f70ff201c40b481d90a4901de0cc89f900be27bc45088210ec227cc255883b0812095c053811300ae047445885e90ff618fc2f5807100fa090426284b7060a229409b80ab00ee185a03ec919041222a203bc95905e501c64fc805f13de228412b80a70046066439186d701e627e41d6814d12be228425f8525053201c453a809301a60e2a038c0d30cd601f421f406d8ff601b44fc803d13dd01b6060805f033200343d984eb13f2102405382570bd6044c011811d00ae27bc16c85c71142051c117804b0fce208441c89f303b612ac48c828707c2229201ec42d048e1c94454400d814a0d141684001800227ba002c09f09e207d40f140018a2a0004002819901dd001606f82570a2a00044fc82d5001a061c1fe86e9053627dc0cc8523035a1f9c4f9827d0f660f9c05282090ee60f6c1e9896d116220ec0be817b0d7600f4002823b035e06d40dc80d900da13e427b851b0cce11dc40489130db21a2c3f6406d92da27dc1fe81e3138619a434c85f3087a199c1c4872d052211a431d8600807b145427a8259098a0ffa002c2d50dd21dcc14d89f713f206640008187001a0014374800d053e0b1c3f389f2800b1ecc05283e7000a080c11d81af036a06e41fe87e713e61f2427881e30cd21a6422180b50729001628a819902f60fa2000c187001a0a6c4fb89f90a2a0b5402f883b00021dcc4e884a3094a1f9c0cc84c513e61764002818d03161b5412180890572092c27081470eca0a24295400593f2145416a818700be00043b9800d053627dc2e981990fce129425187610bd200f434289f3098a0b543b985150bbe2084120823b06f204dc00282f6807b091c2168725115100164ac862280030a6c4fb82d50a2a017c006818700021a140558071000a1d841fe8001014e1bdc02e825700be2344342815313f20a6c4fb82d51076061c00686e9043e17a4450806d043e082c37483f502f202444b283e7007901b64f9827d0f660f9c04880370f6218644ac865500da076c115887f028213dc09a86d680e3128c0cc88c50ba62084452406d93e60c5c14482f4807b06843d9400587ba1f9c4f9400180020f743f389f28003061c00681ad0f02054c4fc829b13ee0b5434f83fd01ba1d8400286e9042e087c15d842d0e4a00f4000829f058e075c3f489f2807b1ecc05283e702ae13dc2ca896d00661092002c06d0bb60a6c4fb815301ba061c00681ad0f0227e416a851500be20ec34f820502fa05c44b684a30f0a01c43e88489048a0254002842d01da067c09a80cb13aa02440e482eb040e00f4305406d8bb60a6c4fb815301ba061c00681ad0f0227e416a8515107625b42518785094a01c43e88245098a0254216819f0e4a04d44ea809107a60f6c14183e711d607440e48149114a13840e1403d80ba09e2006c41f08421dc416a80ff07ce171c0b8829b13ee01dc3d9800d007a02f43c0851512da054c10289f9107602fc0cc80d1053627dc20f84210ee201dc07f83e70f66171c006803d05aa27e420c883b02e225b405e87810d3e257405f8199000a040c4b280cb0dc6081c11f827900ba15dc305895901ae054c4ac842313ee00f43c082ed12ae01b206bc9f307a60ba441388a509e213840e1814d029611c42a789c301ad034603880dd07be0f741ea86d5047e27cc12c81c912ca23ac14c84b7029e0c8c13980d081bb176c45740bf8bb227da05ec257083e10843b880ff07ce1ecc28a8230807b145412a803b0461003620f80ff07ce1ecc2108771053627dc28a800d04aa00ec0cc822c801b1f9c35189f3083e03fc1f387b30a2a0b54210877113a2171c0b8807713f20a6c4fb883b030e0ff401e805d0aee229c305800d12b222c425a85dd0c2e1bfc0cc80cb01ba259417c824104760c6c18c819306120dac1b4887b06fe0e0405f81e30cd602f435e403d833227e414d89f7083e10843b8807701fe0f9c3d985c70a2a0b54458896d116627cc0b8883b030e06740cb89f30b8e20b401e82f1052210ac214817e832f17744578167000a037444482f90dfe0c6c18c89650196090413c86bd014e13c4367418d831a27ca0c9c31b019613141bc84f109c2070c0a5842703b60e8c1fd418d8f520c1400640dd885610a438080dc81ff0a6c4fb88b10842145416a841f0ee203fc4e882b9069e1dcc048807713f20a6c4fb883b0832061c0cc81930dc608fc21185dd0ac62564444886313e6183430583590c9a01744d2896d033a1bd435186e10319064e28a841f08421dc416a80ff0ee606642ef418d832614fa07fc1990122054c07f8077083e10843b885dd10c60a6c4fb88af031a27e441d841912da06ec03b809102a603fc16a841f0842))))) (q (q (q (ReplayFast.packedGroup 6 0x10240d68d870d4616fc3a08d7b1b1e34846948d370e7607643fb893b12aa16843fc8e3b1bfe17a43b0842f05ca238c11e8749070a05fc12d87830332004401e854b13160dc413041ad992e1a8c2df87f11c7630845c48c0f0c4e06b21adc7a103c10b6e49582990a4906b66c38dff044e0cdc635838b035a1a1a134c2db124506b662b81d306b502ee62b81ad0f99026e4e480bd0b5e1e5203acdff1c26226c3f983770d2e082c16e80af0cae13947038269097221c2027c98b009e026c05d807486b3037c12b82c900ba1cc21a7c409054e066427b87d304ae029c1a7807707890346068870b06b10ca626a8328871b27bc60785cd08190e2e6c38d7b1b1e384c6ff89c70c821fcc34b820b065a02bc32b8e3309ca389c7148e07090224c43c6824e871317a437e438589f21522156c19905590e067098dff18ae226c3f9817d0d2e074c00a8179030a19043668e0709ca386c10382ef065a389c71480af12621634287835082fb384c6ff87f307e20574438817c85f712ac20c80c3071905f67198e071bfe384c0ae82fa81cb27c428a817d01ca08c21bec62718ae05e40cc8185034e005412b855086f3190c116889b06fa169c33d887106f10df66c381d70c821a0436682739c0e09ca1bcc68109fd0a8e0c180c284a710040e586851316094c02742698d02226c3f9869704d2082c7138e2905ba120449880af0f1a0a8a0e5c25701be201a0d8cb9f17121cdc10f8d8f1af6072c0d84111895621742c1811100a9072e0e584a6869b0d343d141ef9c4e238421381ef0d490dae0e088d286d313ac255846a86bb38cc1774193868214540c9435b92fe13544ad435982f20612139c243048b0914139435392a21a8c4a243518c8a092a1a6c7b912f603b21a5c2a3015d0d164fa87f0867f27dc1a584e2866b0e7c175409f8216027a14ec29d03b50c8e70382fb9c360bbe11c87388577361c1cf82ba830711740c142bd863a0bea14ec29d0579096634b82590416389c71482dd09020bbc057430b9a52075c0ec8268860b27e4423835a857719e415d425184160942181c0af06590c0619988708017161c00542ff92a2184a05cc409014e02e217ecc0f064d0bd671d865685771a0415d42f18b16093a177c27705450bb61cf828b8cf618f419b828a84e7082c139425184a20cb2175c67b0c7a09a2168c8e10a410b1e6c780d111ed096634b825885771cdc14542b98d2e08e421a8e12854721c432b8e0709c90a6e703822e8527089c6c78681043e0a2e349889b04eb082c3f98273865a38cc12842698d02226c130c6930fe609661058e3305ba094632b80ae849f36941a9424b8ca238c2122c4950d29090e24a8e208473206434a422f90323882116cd951b55089e6c9867c843f364c6d542178c561992105ce670cb1081e733865e815f399c057400b8aea1e6c1478c290c4e1cac62f859d136a1fac4c18d931b52226c40c8e1f18e624f46948d3f135e35ec6c78da510da381c70d8e350b1a25c400586650cda179424c86790d021a5c219830304d23a42102c35d13f1080e1e689f883eb0bfc4f840ef81de27c2075c0eb13e1056e20c815a837706ec4fa40c789ea031a0f9c3cf13e106960f985b2833710740cd417182e206920f9c3270c5107c6255890683b3361c0ec41e78f3a0bda0f0c3fd058224520ecc6a9001a364a0ebcd870cfa19e46c9839f1ae2065a006c7bf001a1f020eacbb50cb62eca0dcc1b913f1072e5da8bb30b06196c1f841a59a6a27d439d81a4837306e438b86b70ebe017c415882483770a6429b41b993ea1fc20dbc2a303a106c66958d3f0fb106b664081f318fd069e00e801b017d034607d80fd01a10416081810501a100560098015017d06964c18599032d034e069886c834327dc6b9839f072103fe63580fe812727cc160831d012506764d787c082e31cec0b841979a52010a07fc98f01fd045604e812f0229010e3d7804283270b2c1eb86c6831b0aa44a5418b93ea0a9c204830a830f325c02f8c9482ff017c070823c81d313e428c854e8023004c0084055819e0152073c0e701d20a4a017c02f0df505e663584d5036d05c64c187970f8905ae26a82fc81ff31cc26a893c8137026c07f414f82fa09bc0a7840713dd055e3ec871e829f05f44fc89f1040a10bc3fb41479a5634dc3c98d3f1af61f046ca867f066e36a46d581418b4e04de6c38d8e826b23e4145411384b61df40f140ff91de0472002c37b000a1e72079c645092a387c24140ed938610c206ec9f107ee292429140d989ea098206bc48d03cd034e6c3827481a323a40b589f30b5e27d205fc76d066a213205ec9c9001a19da055c6e312c902964f981db06f6024a04fc3270bc63042049c3dd06f901f615384f7081224fa038c1d10d820524180404393061f14006c96f1a7d00064f7800100be00344fc821d081200f4123842d0e4a22a201ec0a7004500363f389f309560b0c000800d13ee26dc12889f9044a0874108850b0a22017c2f485d5081200f44fc87250e4622a201ec95f038227bc3b082470dd6029c410811d10ce076c1bd8289007a04dc14a403d896e1cfa006c001044a087402f803d00ee00340008a490422089401e8409014e087402f82c900a201c403e811d008627ba006c00d05b101f6210814709d60754469829901a624aa038c03d0002) (ReplayFast.packedGroup 6 0x1ecc3ce853509b206bc041805d0c5e09e2072cc9718ae2e2404f8c5f18d631cc26a893d0216032408d89b51a521ebc6b886610cde12640eb801f068a10240cc8dff18422e7c12b8c0f0306256c2c4815703b20cdc0ea80a704ae066441082c312da03bc0e580df01ca124c0bd849b0dd2037406386c700f209f411d84f903a21f242f6853509de06d40d78667115611dc48941d59b62384c6ff889b0fe61a5c6c38d711af6363c63589f7171207540be8e271c520acc4988d871ae227dc6ff864101a6381c70d84e5040e0b74057858d1c5e092c2c28e2683fb27bc4f8869f0bd2175c07588a883ab384c6ff8b89113605f43f982b31c66034c19141c9933e12120bec1d50b0605f20d6c1c303921b8c4b041a784821e7200fc9f9035a007c13040bf98ae06140d38015017e07f4117426183561a0a12cc87700ed091634181aa83c3211c2fe87f906c5007e5c48c5718d6135404f8c5f18e6007c49e8c97043606b20c1cc210719007e3f38245192e27bc2e68c571712027c62f810b0192046c3318217067a19bc71d8dff068a30844f98d210b5e34a43d7809b030627dc6b9819703c210d4607862702f216244d78d7b003e36c43f886870c8608b444d839f00e107864f785cd048a3484694834518ae2e2404f8c5f0216032408d8663042e0cf433787af0136060c4fb8d73032e325c0d68e3b1bfe3084709896d0fe21d046bd81e113e60d6c1a241e19b620cd47138e291002120413b8c0f0cf6189c340817910960782038c67b10e21a04139401f93e627dc14689f103321a8c16083d705420cfc4b684f30732147c038801f01dd0786116889b1bfe384c12c833483070d1462b8b89013e317c08580c90236198c10b833d0cde348469487af013627cc12289f10332325c4f786a303c21fc40c189f3068a0b043f889f1033213dc1fe8257002e029c0aa88ed04c1060e6d8825706f235c414680a7056225b40c1845305d50de662b809f18be042c064811b0cc6348469487af0e82003421a84d518d638ec6ff8d7b06f21a1c0ca895a85d70e6422042a390b61dd443142618c4a1d520f0c1ad0b4e0d1462b8b89013e317c08580c90236198c10b833d0cde348469487af013627cc2d78245192e27bc35185cd09aa31ac71d8dff1842384c4b681e1035a20dc4b685a7068a315c5c4809f18be042c064811b0cc6085c19e866f1a4234a43d7809b13e616bc12289f10332325c4f786a30b9a13546358e3b1bfe308416087f11162205c1cc8d370e82225c3d0800d181e19ec31381790d0e35f431e833704c21d4412b42619c26169c2e68dff05ca35c432182a306e22e7c13086dd117212820f0cdb10fe20dbc69b8741173e0e643fd800d0cf61a040f08d71051a303c31381790d0e35f431e82eb1136389c71484ff08fe120443885c9066507866ff81ad0b4e19ec340896d1c2638ec62b8c21171235ec31e82eb1136389c71484ff100224bc43885730c8609c40f042e5851a0f5c42d88348547384c2d38dff18422e24321837104c213fc7138e29049e200449785730b15096671387f310020962122c21b035908f621682470e4a22a2061c19909ee072c2e2887f0d3a23b43aa84570185041e62b8b89032a041a117c85d0565006e6bd83788033095c0cc8019003623b452280d68437088c16788a883c305e434341ad93f206b462b8b89013e317c61089ef0b9a07844508c970e8a303c31341e19712315c04f89ef035a173462f8c2118d61354639863512fe303c31341ad835a27e20b3c8b10bba1e244578166835b1fc469b8d871bfe0d145c4810b18ae032404f811b13de06b44508c970cc226d40b9873b0136078410d89f71ae60e7c0b886790e6e0cdc117821b13ee27bc1a287e713e60d6a117cdb10fce0e7c69b81710e6e226c21a8e3b1bfe1d046bd8d8f10e2381c12182448247102409187fa843706b443d41e1868a2e240858c570192027c4f781ad1142325c33087f1023626d43518d871c7637fc709896d0d1e270c2df893b0d32244c4f98d2109661fec341895f03c20e7c1ad828d117a36c410d87f70ff2266a10dcd730436389c240847f0ce2004c4068507081107863fb87f9133627da0d6c345035a01f41a287f113de315c5c4809f18be042c064811b0cc6085c19e81ad03c227c40cc8d8702e634dc39d809b1ae205c41138409086a1a8c71d8dff0b7e34843a087fb1a5207646bd83371b1e08f46c38d7b1b1e27cc4f88199192e13dc21a85cd0fe238ec6ff8c5718422e24607862702f21a1c4e386410472082c16e80af0cae38cc1178e07049e0ebc1d4887f064108f66d8889b047227cc27b84351bfe082c16e80af0cae38cc1178e0710e20ebc1d4867483c310243b085e90d461fe42df877f13e61fdc21788e3047a1bf40bf819904b6029c2e2803d054506b61a28b890216315c064809f0236085c62f8663067a1fc40b98d370e76026c4f786a30b9a38ec61085bf13e634843a08d2903ae07640d683910d461fdc2df89f30ff2361c71d85e90ec210bc172823d02fe096c4b1819903c2287402880a71b620b6c1c2874d00e90e4664b835b1b62361c62b8c0f0c4e05e43438d7d1b1e01d20d6cdff068a2e240858c570192027c08d821718be198c19e87f102e634dc39d809b13de1a8c2df8d2103ae34a43a081d9066e003470989f71ae2)) (q (ReplayFast.packedGroup 6 0x32404f811b136a35cc6908c5f18e624f40cb82170cda179424c89f71c2637fc3a08d7b05da389c09785cf0d0d013e00580010689002e3f389f309560d1416189f100ae26dc02784090016106415384c101ca178427788f90fe209b415a881300ba250427b89ef13861a3c45e860f118d002e00f8497068a013c00f89f100ae1f9c64b85151b6227cc0828d71001627c43f389f3068a0b0c4b68409003e015c4db85151162270c34780ed091e1a642a483090e5a0174432400b8fe237fc3f38d211712042c62b80c9013e046c4da82170cda179424c84d518be31ac639893d03ae1a0469487af1c260d146c38b9f13e616bc6108d370e8207646bd889b1b1e1fcc0be8271032a0e044ad80030e161a1c0698e071c360d744c58c0f075e002a076c2cd0bce0d32027c9f100ae1f9c4f98345009e03944e285490d05013e00f849713e213544e08e13068a015c2d3801f136e2e240858c570192027c08d82170fce34843368c97136a179428a8db113e612ac5cf85af1bfe317c610896d01da2704458868f0bea013c2f38479038a04a409c890d11961bcc37c87050eee06a40ab859a81db31ac639893d1a521ebc05e81051ae2260c33d86810fe2205c69b80ed09de35ec03d863d032a226c4ad87f30d0e1a5c32188711c0e139470d8207065a02bc2c68831049504163e781490209055e4cf89a5140903e63e7814901dd013e02787a280af007c24b87e713e627c44fb83450f9e05240824025880a107420d85d10d820b5c02b802501f20c22012c0250a89053e6c78737020d034669b8d29041e37fc33d868118ae0a2c09680d1094104be6b989f71bfe0bb47148931090209dc33d8681025b37fc31e8643113621c408cc7f31c0e045e34b84e504a104466c787f31c4e38a434b84811262082c3c6834b0659041e1b88070803727dc2758841002e0a340208754800f31ac69b8c571712042c064809f0236317c610862709ae0ca40cb8217067a19bc69487af017a37fc1a2817901da001c00d410584ae030412c80ee81f70b44057408b8bba27cc255828d09d6211c46b881b126a14e4444808b011a06b2077c56f05b1038e4f9828d1c4e38a40f78481125e24c407d808281bb0c7447086470529020e4f981e90a7e08641bd8294807b1b8c1b5401f8106095c1a2801f007a0304000856f0f6608c406d88770b8e05243e787e713e50266077811703b5020e4fc89f10bd227bc34f80eb0bae22a202ac9f10bae1a7c07588a8808716d40f7403d93f203744fb8043003e00f44f7834500aa112c16186a31152102449b85950aa5010e02180558fce27ca021c9ef01ba01544508c9713ee20ec01e801f0832178460784ef10821fc402189c50a921a0a021cd7118ae2e2404f8c5f0b9a30843138745173e04440fc87931af634dc08580c9023626d469580430cc219bc24c89f71b6210d46ff83451b0e089c34081b11136363c3f38db11ae2048c343808280ab01543f389f280ab0d1400f80dd007a07cc3f884ab02b60b5426082a707fa053c37483131026068c07189d105be026402a40dd8fce0d144f7803d01ba007c4f980e58586095c0cc840909ee029c43f885505f60dec02884ca81bb27c434f85e90bae03ac454408390e2190470386450d36090c1ae403d803e00f44fb8083089603944f780dd02f625b4081816681071f9c01e89f701ca0dbc4f7803d13ee0d144f9801f080a177445884ed047a1fc404140ef825e046203dcbb5176621742c1865501de1104333828900f503be42e8801050a1edc2b940bf84ae0464096888f10cd00f601e89f30fcd001e62b8b89030a02fc082822b111a001a076cd29020d03763508939009f1eec076403d93ee21ec5c4810b18ae032404f811b042e317c331833d18d631cc0d782570332135400f83450b5e2e7c07289c113ee20dc2d38e1313de17346b88dff18421f9c2f68d2109de179424c81b5192e24f460781831a52065c4ad867b0b1226bc6bd863d066e1fc469b86870c860dc40ea8db101be037411d8241007a03bc703824f0936124c2028d3704ae066426a8c6b0b5e2e7c2c58583014e055c2b680cb070e078a01ec0df080a37fc3f982571c361394177803d009e1a120eacdff0fe61a5c6b889f7171221c47038e1b09ca081c17782dd1c4e38a4057892f126216342b9827b049506d61678223115106be4f789f10d3e17a407585d71151041e69b8d3f020d05ee3c4868f138625b4351873c829f053c37487b30b8e09f2072c0e50d1e270c4fb8b890216315c064809f02360d1400f89ef03fa000464b89b50cc2361c2e68d711bfe317c61086a312da1f9c19c891313e634840b385e5173e126460786270e8a34a40cb81d702f627bc4fb834503fa25b407286a313860ce40b383590e5a15220bdcdb10fe21a0469b88d50362226c7098dff0fe61a5c6c38d711af6363c4fb8b8902fa129c343864101a6381c70d84e5040e0bbc16e8e27015e1204498858d0f1a0d420abc2c30926053c0bd86e906261b1c13e809705cd03961a2801f13ee27bc0fe8001107617343f389f31a4203940ab8345003e27dc4f781fd00021f9c69085cd107627cc07287f111621774204808282af18843fc87f7018f25b431c86370c6209342aa4083858625b435181991042095c07780df0926126c37480dd0ea2031c13e823b0482) (q (ReplayFast.packedGroup 6 0x19b433984991b62317c6108dff0b9a1fe43fb800b086a303c31387450e8235ec00b87fb09d627cc14684190956144428589350726194c41e813503be02340cc81ac802f38ec102837d0c8608b41cf81068017001c6d8801f0bba1fec46b89f70fce27cc423881b0d4617341a285af1ae634dc6908b890216315c064809f023626d43f5898301f619b4339849918be3084709896d0732002c35189f312da0e640cc87fb051a125c0458440801738ec60786270e8a1d046bd800b04320ebc0f080d0801727cc14680291b6237fc4c582ec800f1fc44f78017000e002a00cc7610bd2140c454400b8d4603ac3b085e90a0622a2003c3450fce27cc005801f002e001c204821d0422089400c801b1142005a00dc0a703960f2441d87f90fee01e4217857a803327dc27583d704fe072c1b5400b802e1d8435185e900320d143f389f30b5e34845c4810b18ae03ec064809f023619b469b867318be005c45086630fd6272400f800b0d4617a43b080a3000e029c6d884091c760844112805f00460b2402e801b107622c41ec87f90fee10bc1c480a9070a1a7434886b512da1b0c3d3401b9bfe27dc6b9807d09d60afc4c18e1313160aea00cc0eb0a0622a200bc7e713e6001c35189f100320d14160801b054e005c06f887b069d005e00b89f7051a13ac1eb856f0af20d8413f8145004a1b041a18540803727c400f801901be143428983450fce27cc2d78d211712042c62b80fb0192027c08d866d1a6e19cc64b89b50fd6272400580071b0e38ec62f8dff1c26006c63584d504a631cc49e8d2903ae1d040ec83370d26082c19680af0cae38cc3f989c70d0e060c4ad4019868a1f9c4f985af1a422e240858c5701f6032404f811b0cda34dc3398c97136a1fac4e4800b13e2001c6c38e3b18be37fc6d88043086a0064021800710f60d1403e89f6803331ac26a807d09ee06646398d7102aa24f44c181230e820062021cdb1068a1f9c4f985af1a422e240858c5701f6032404f811b0cda34dc3398c97136a1fac4e4800b000e38ec62f8dff1c26006c63584d518e624f469481d70e821a040ec889b0fe6045c70380d30d0e06544ad401b801625b43fb826b12aa1fe400389c30d1e244c13487c306aa21ec2b481b30ffd001e10d87f1000d00666bd814e800f27bc00383450fce27cc02189f1080a0b0400d83450fce27cc02189f1000e0b0442386a3002e0d0c3fc87f706c600640cc84f70c59006e061804313e2001c423801b10f5009600b80cf116a0c8200dc01f0a261f9c1a289f709d6006c4b98199009d006e3f3801f068a27cc00b89f707ae13ac146840505820f2402080cf00aa27dc4f786a3051a0f5c19f840505820d0c3fc801b0fee0d8c0cc802480ab10ec143814b0a8d001e4f787e7001627c402b819900aa169c1a28d211712315c04f8c970fe236c402184351c762e7c62f85cd0ff621ec63584d518e624f403d8d71181e001a03dc9f30b5e042c62b80c9013e046c4da8d211a6e1fac26a8c5f18d631cc49e87410f7e03ec33685e5139210d46108dff051a303c0c1895b0d0e35f431e82ed11361134038833310ba160c27b840910fe1d5202bc4b304d627ba02acd730fce002c3f88c571712027c62f804313e627dc4f785cd192e2e7c6108c0f130a1d143a08d7b068a16bc08580c9023626d46908d370fd6260c07d866d0bca27246d884351c7637fc13081790d0e190c116889b073e01c2021c21b13de0d143f3800b12da27c400f80430a2627cc4238199138217b427781e1009e13546358c970b5e315c02a896d0fce27cc00f89f10d460e641a280430a26101416080df108e06644e085ed09de013c12b828d10ae216c1eb8889050e225c172861b0dc6070404c40559ae217342d38d211712042c07d80c9013e046c33689b50bca317c639893d1a521ebc05e8e3b173e30846ff8c0f0306256c2c489af0f7e19ec6bd863d0fe20cdc69b868700aa190c080810306e215cc17884fe809f101406f89f3058227dc14683d713de1a8c1cc82f906360c6402789f7011a0a5c05f404f86f6052c3ae81c080871f9c6908b890216315c07d80c9013e046c3368c97136a179400589f11c2638ec5cf834513e616bc62f8db10fe207840278057033234dc63585a709aa1fac63989c9127a1d043df81051ae2010c4f7404f9b62325c00587f109aa078402b8847138217b427789ef1bfe0d143f389f30b5e2e240858c570192027c08d82171a4219b44da85e51a6e1fac4e48c5f18d631cc49e87410f7e169c33d868112da38ec5cf8c210b9a1a8c1cc807b04e205e43438d7d0c7a226c27f8c0f0601010e6ff89f30b5e34840858c5701f6032404f811b0cda26d42f28d370fd627242d384d518be31cc49e87410f7e19ec3408e3b18421734607818312b61a1c6be863d0516226c0278042820b37fc33d86811712027c62f8c73127a1d047098d7b025a173c34340fb8192085a02bcc9700161fc426a81e11b621f9c62b8b8918d638ec02b40ed8bd21d840a8840681cb27cc275828d095a14e4033845880ab042c064809f0236085c690866d136a179462f8c73127a34a43d780bd0b4e260c33d87411af618f419b8d371c263084607818312b61a1c32183710fe613fc34b824f0416162c196885d01f5013e27f85830601002e027800b0bd227bc02a40578216) (ReplayFast.packedGroup 6 0x2e7c60780f118be31cc49e873b005e1f9c6908d290e8200344fa80fb067a05cc04d8db11c7600b4003826300b6384c6ff801f1a6e2e240858c57019200a41a48c97136a13546358b9f181e03c462f8c73127a1cec01789ef0fce3484694874113ea03ec19e8173013636c471d802d000e098c02d8e131bfe00c445888a711ce18cc4ad8687006e098c02d800b10b620942c980e10266218a01bcd8703ae076406989c70d02046200fc9f71ae235ec45388e70c66256c3438147025a169c00f40319a6e2e240858c57019200a41a48c97136a13546358b9f181e03c462f8c73127a1cec01787e71a4234a43a0800d13ea03ec19e8173013636c471d800704c6016c7098dff1ae635ec1768e271c5211fc0e988e7066205e43438643025e08b46c381d701a6226c1cf86410d0203ca017c9ef13ea001c264802d09560b0c014826300b600bc137849b02ea127c1f189f10e52236c0cf89f708120a3427587cf1292121c298806708820534154831d06f603a406b82190d22242c4878933125e04fa017c9ef13ea001c016802900621024356802f01d60062018c02913ea001c01689f1081200be25589f509920b0c0cc826300b6121c298831d01d200c40cc84ab04c60a3427585bd11a600bc10680d501b62462018c9f7107617b42778031029614f42de81fb0cce0b8c0508497103e0132018c19904c6016c1bd802f0062035406d820d009900b63f389f2805327bc45089f50812001c4fa8825171237fc0038c0f008601044fa85af1a6e042c62b80c9173e03c464b86610ce6046c4da89f100b6035406d802d041a0884018803713ea0b0c24385c700520dea01bc7e71a421fac4e487fb01be36c41308054805b27c406f8db101b603545c48dff000e303c021804113ea16bc69b810b18ae03245cf80f1192e1984339811b136a270c02d804d1c761f9c69087eb139200dc0b787bd058a0a0c01681ab0d0500b643d8683009e22f401640378ff627d402185af1a6e2e240858c5701922e7c60780f1192e1984339811b136a27bc6ff80071c2603844f880df01aa036c02687e71a421fac4e48e3b1b62010412e89c300b609846c3805500260ebc42e83ab022a027433c81a5096224f401b80451a521d0442f830b03b2057403a855f1b1e185c6bd836d0a9235ca02ace3b009f27d42d789c31c2621ec34187f913ee35cc2f9840b13061a3415d8025063a262a026c1750b8e0d1a021c7e713e5010627784eb0c0a1782014c14b0b62199a012c96d131a1d8a003c00713f1008e06d8076800f001c3f840218f920bda00fcd871c2637fc00f400b906e205a003c00b000e13b44f7401f83b235ec44d81110525002e01280230016007c28a83450fce001c0cc805713de0f241dc83bf13e60b04351893b0b4221ec448894112aa1a8c41d81c912da22c42ee89f31382205c3c88775049a218c45488530d160a9c21b873304920c7c20182f905e60c4c08782890042118c23281e4804b27bc011800b003e20ec28a81c90ff2001c71d83450fce27cc6908b890216315c07d80c9013e046c33685af1a6e19cc62f8dff0d4624ec2d0887b12aa1fdc635866309aa31cc3f589c90dbe325c49e8d290e8200a43f38c571712027c62f800b003e008c28a86a310f631ac63984d5000e1fe43fb86df192e24f43a08d211a520d144f985af021603ec064811b0cda34dc33986630fd6272449d89550b4222c42ee88af00ae066470983b91c760b046ff8025107607244b688b10bba270440b8791054500960c18d8703ae07644ad80e5066e1a1c0f78693004900a66b880411162177445786a312da27043c88775049a00a4454404183ae076419b838b0d0e060c4ad40298d1604ec54284c70df100964e3827480471f9c4f989f7051a002c1eb84eb003e0f2402083650fce27cc1eb84eb051a007c28a8513068a0b0402b84ad050e0be40ed831b0632052c21d80b5111e06642d8401b93e21fd429d400b93de001c00586210ff21fdc0634017894222e43b3876f08dd002e003802313de002c4fb801f000e1f9c4f983451712005c0128c97030e08741128229114213dc29388550a9a0dec0cd829d058a006a012cdff1b6227dc1cf8d210216315c07d80c9013e046c33689f30b5e34dc3398d730932361c21a85cd1842303c3138c5f09ae0ca43f589830e6e226c35187450e8235ec6c78025054e0a3420c84c1058612ac288850b0f9e11044b68109029a113c2298369055a270c2b886890afa1fda012ce3b00e1005e00387f90fee005c36f8c96802f005c71d8e130b9a37fc6d889f700160e7c3f38d211712042c62b80fb0192027c08d866d068a27cc2d78d370ce635cc24c8d870cf21a0462f8c21136a1fac4c1873711361fcc08b8e0710e2363c6bd87410e8a303c313402389da27ba00dc04d036d005e1a280170002325a00bc01f0fce27cc1a282c31c2617346ff8db113ee002c1cf8d211712042c62b80fb0192027c08d866d0b5e34dc3398d730932361c33c868118be30844da87eb13061cdc44d87f30d2e123c24b8c0f0c4e1d143a08d7b1b1e21c470384e51c36081c19680af0b1a092c32286410d0e05e434c854101f1002e00389ef0016325c3f7824680170d143f389f30b5e35cc69b8d211712042c62b80c9013e046c4da87eb1306001c2ee8847003e235c4fb881b01f6)))) (q (q (ReplayFast.packedGroup 6 0x156437f40318e061c1c2e0402f9b0e0e7c39b402d9b0e0682015c9f9138226a441b85f0804f1f9c4f940258c9214bc30e402193f220ec4d685fa803f1acc2b0401d81c2177441240178dc61d8411a4007800e1fc2005c25503321b9a003c017000e002c0c540198476069a00bc9f30fcd002e00589ef09da27e400389f5001627bc00b8019008600741608025003e009c64b86ad0b42061c0cc825503760ff441d88b10fce00bc00481c90eea119c4ac889900b62084053811f00560c74010878a8057029c015819904aa1b9c1fe80cb03b6220c022809700e609f2013c9f5008616bc5c4810b18ae03246078327023603ec62f801d0cc60cf40b98d3718d631cc26a893d0e762724003800b002e00644f78025003e38ec0cc82550dce06ec1fe8d871c2637fc2ee88b1115e1f9c69087411a520764013801d001627bc00c800713ea005c02182c10fce22c42ee819904aa1b9c1fe828d09d60f5c02d80df014e047c327886301220d9c18e802c804f075c19b8d711af6363c02d80df1042029c08f864f10c6024401889f500b60ff41608d9b075e1e7c042830d004e0082018c3710fe61a5c105832d015e195c71984a1000602ac45c40218262134425e8020805f26942ff402593f2002c4f7802513e2176c35685d701d622a2012c9f9003220dc1c780250e4a1c8c4544025802e00bc28989ef002e006400585dd0f4222c40038043037627d41fe89f9106e0e3c00e825503322704160805b1042029c08f864f049a218c454809102ca009418e831b0632223c4b2402f93ea010c00e8019000e002c4fc89ef002e270441b819904aa1b9c2ee87a111620ff41c782c10ea208cc48b8241047605bc02d80a7023e193c12688630c4622a4048895902ca0f9c3068025053e001426888d8803f066426481f10a2a00ec20f8030803327d40218017058200744f7800b000e27dc14684eb003227c42ed83fd005e003435685810dce15e41bd805312da007c243896a8033001c4fa8017003a09540cc89f709d6010c14682c113de0ff4236802f0dce01bc1cd8397078e0dd41b9878b0de212f40f580cd06b5005e4f789f900161774026800b13de27e400380430032188446e85dd119e22c44578017081e0dbc6d88b890216315c0648c0f064e046c62f801d0cc631ac63984d51bfe1f9c3fc87f712a6013c49e8c97085e18e4197404f93ea16bc0858c5701920c9c08d80fb18be198c19e81731392348412a81990ff6384c3a08d2903ae0764340889b0d261fcc7198207065a02bc32b8e3b099224dc3c58169019603a435c8691031a242a026c9f10bae22a435680ea803327e400585dd13de00645c4810b18ae03246078327023603ec62f801d0cc60cf40b98d73093227dc2758043051a001c4fa800b0bba36c46358c7309aa27bc2d78e131a6e37fc0cc8255009e0154003801d04aa066402189f9001627bc3f3832b02a61fec02640559b0e0e7c37386790d021f9c69087eb13061cdc44d87f300aa37fc3f9819913ee13ac14689f51b62135416184ab0992000428884970f16325c220893d0e8224a47038e1b06ba38a42ab898b08fa023415f888f07c21f2a02ace3b022e0aec7038e271c5224a423f892f12621d0449e8c970ec2084446980030ff6172c041401993e213ec3928018809f27e44f7800b009e325c02a404f9bfe384c6d889f7009e0e7c6c389f5008616bc6b98d3718ae2e24607832718be042c064811b003a198c3f38d210fd6260c39b889b0fe603ec19e8173093219e43408199000e002c2ee8c6b18e613544f7893d0ff61d046bd89291b1e381c03a8e1b1c760d7425586070e52038a02ac42d048e1c94454404f800e007412a8199008627e400589ef0fce0cac0a987fb009b27d44fb84eb051a1b9c3e5857f06f60e4c17c84b31275007600e89f91386224c020c6830be500764fc89ef0016177427e87fb033237fc6d889f5008616bc69b89ef181e27e40058007009a1f9c6908b890216315c0648327023601543f5887b1ae603ec336867309320074009878b099238ec0278408803b27d402185af1a6e27bc60789f90016177427e804d0fce34845c4810b18ae0324193811b00aa1fac43d8d73130603ec3368673093227dc0208db11386384c6ff805700f221ec4fb8043003a142c03b401d800e05d44fa84c9008627e443d89f7051a010400e81530f960e4c043857f06360c6429c837b0b8e052c02c843b0b7a11ec0fb401d93f2002c2ee887b13ee27d406080070992010c14680411386017c03289f5099227dc00e83170532071c41388030ff2021c02c890880cb19c40a58067087610842d8806900d6019423d84750dc6070c2cb808707c201c203cce3b0576389c714847f090219c402f407784820aba038c1f7031d017e34188bc80af27bc25584b3127501562ee89f9138626d43ea8c9710c207fc35586a7109e1f5a026c24513f1010e4f987e6806f21dc11b403193e2050c3b88734802b363c00a88f6805f27dc275808d073a0d041af400b801627e2016c02705ed00a60cf838e803f27d4160831d06ae12b2006c19f033213ea005c00d001617a44f786ad0bae03ac454400d8016001c4fa805f1049002e4fa800713e2002c0538508801727d420487fb005227c40cc800704c61b9c69b8b890216315c06480290692325c4da84d518d6) (q (ReplayFast.packedGroup 6 0x49c092831b0d7e096c133806313a6067c10984130d920eb405b40098056270441b80290e22274a000c7e70056174c00087f113ea20ec00480c5002d00263fe81990d5a00543fd8008802b004c11f81db008e1c4427c887e801327cc4fa806d12da0e62000c7f110761fec01580130002022402789f503321fe43fb82e109de274c2fb87e70056238c3bf801d0011000600a800113e9005630a802b0fba27cc00a402b800600ac003403b93e627d42d78d371a42135449e875b11ee315c0bc80490d0e169c4404039837e2772004c7590d5a17dc00485a111ea0c3a017c02f093900de21789f8802b145400a863e806b17344f7402d8966255c01689f28067211c4fc402f8a620e92016c2c100d900964fc88510e4a17ca003c00700430c1400140118eb6361c008401d80da029200ac3dd0596145437486c68023004407e8014802720543d280128033031400bc257017100566c38d7113ee1cdc10f801507e1004e4f987e6802335c40cb875b1ae227dc39b821f058e143a007c9771309001631e81410459000e4fc8027003e1fc44fa82c30006001420486990b5900163f889f5004e007c20482c30006202c4f7801d0b5a13240b4878b0022003c4f8803b001a098c24886e709ea0dfc0ed86710ef204ac2748004801f003c003801f0fe227d400184c9004e0b0c3c5840902d2032c053826310160c6c2d6829f002205d406c81990ade002c2488821110601ec0e881db06fe006443b8035011a1de403582e305d204ac056400f803e1fc44fa80030992009c161878b081205a406580a70b5a0a7c4058069037205d406c81991042220c00c80368007003c0348007000627e44f7869f097e03ac454400f80061fc44fa8001003d000e0018013000e003c4f74013800627bc10187f88007009c00f801113e2064c6d887f113ea325c5c4804b013e0e7c2d78d371b0e042c6358445055601f44da86731c26000c6b9826500421f9c00887f113ea01f470980171bfe009c00f89f1032636c469b80031ae6325c5c4809f1842012c22289b513de1734607862701fe05c4017889b0fe60e7c6c385af02160aac33982650d020a34255876918d60b0c690875b11ee363c438805f0ea600b41ae86871c4e38a4240892f1262167c19d8b9f0bba14fc0308295002600940ae402198ae135438a893d02e200bc44d83770306256c44288f70fce363c3438871005a26e4032401780ee27ba001c9f1102a001c4f789f90332007c3f889f50812004401382c3107622c403e8257014e097c2ae851b137e111c495803303c601d403982a9060e000c4b689110766247422a86d10b52015c43180e1039900464fb80170ba627dc00880170372001c1318975033e01ea00bc9f7002e00444f8825d13ee27bc01089f713f220ec45880110fe227d400e80a704ba007c0ba840900b613241698027058605a44d685ab0ed21bfc308819110c604f44ac816103d2207c1158133023e03541f94021800e066403d4011802227dc0108669000d00864fc89f713861c4c010401793f2270c00b89f913861c4c2db40178aba001a008c9f70fe227d42048027003e0b0c4fc80a713de22c441d801700021d8434f85e913761f1c28181f5000e067c12d8783135200e412f851b070600cc0f1801100e607b44b684c106f6244415481630b4a1dac4c34017804e1fc400f89f5058627c412b8043033227dc4fc883b000e146c039855d137e27bc12f871d135222c44a886a3012a124c247806f05221fdc3fc80170e421b940ac8904808727bc4fb80430b5627e44d6883b1162166c38c817680e7029c4fa840900e501ee00f87f113ea132401382c30f161574204816901d1003e4fc800f138622a434188510be501de4fc83ed135601da02fc9f907da017c6ff89ab00ef22a438d84de80bf0a6c02f806480eb029c20482da80df27bc4fb81030b52057c47f852d120600c4140406783320802021c8b100850196032869700de019c1964069937627e2033c0af00d238bc033824a80e701cc0b4852480e727d402889d6807317a445885a901ce218c0b0803880d705d42b340678a2e37fa025c2fd0f31007e00f800705fe27ba024cd371b0e348426a8c6b127a249c6c386cd0176159200fc3050092009c35889f9105626ec3f887f901021dfc4fa89f70046007c146804b13dd008e12b80228087179c021404980920f0439389f913861c4c2f98851109e04340394061804e03744c5405980b20a6c70982b9086a01d202fce1300be10d41ae4049860a25b44f786a313e201dc17f89450966009c14687f90fe227d403089ef00ee009c351896d0ff225144a6895509660a3402489f880c3095c01189f90097102405382570fee0fb438c88a910b221bc104892b053e1d3c0e8869d0096018421e40498bba1fdc3fd876907da102c38c88a90b460124326864b09a619741d8401f93f21fe44d5801f064a1c6c454405993721a5c02c832d015e019c422806a80af177418a405580aa20bc02b40798fe608e403a407793ee205203ac05900ce0c0a039c609115101c62ad8a85056d00962af802480df38d4103406b9c6a0bd2034ce350b19019e71982f480cb382470d405f9c0e1a6a02cce3b0415015e33b822680ab19dc33d405381da27c2027c1c913f101364fc899d137a17b2022c1130d9d00962b580248087) (ReplayFast.packedGroup 5 0xa1c01e8414800b27dc0018007110e228c1dd85ec8003002c002819913e200b400089ee801700b400f823f13e200044f74005805600144b6835313dd001601b89f1002e25b400f8039007600141cc87fb0016029c4108257018a004c0368019023a14940238965024a03d427a84e701ee079a005c7f113e9001601d8039006e27c400b896d003e00141cc87fb0fe2002a002c01f007200ec01b89f10026005c4b6802d000a096c3c7877b150a25141cc89ef0fe21fec4aa85a113ea01b4020800d009e28141da88cf001e27d4016801f012622b2007c047001e00b400f804712ca032c27780910d72064430880310301003e01487b50e5e0072005c255001600944fa806d06f6076c01f878b05ee12f4268818907ca0fbc03340058fe2007c00289f1006e00ec4f7802d0ff6004c00b802513ea004400a8093014a011c27785ed09f221fa002c96d006e325c6ff8039007627bc038802d12ba143c3fd83991a42007c03f8013002e315c610879b069226d42f2803518d636c43f889f51a6e16bc03687eb181e0a3c2f18715005e1d6c0ce80550d0201046b888f7000a226c02c801b10e2003c09b4041811e0a3415e8964807700dc2df4039806e16fc4f940378d4627ba00bc017002a00b2017cc6b02d500b600f87e70f4a27ca015c7f70ff200dc01589ef00021e943f389f2805706ac001401d837a073c01c401b803a00ea00bc017003500a64af89f8804b0224009c013004100760098020800300044fc401b808227e200bc9c313f1005641d89f8801b20ec4fc4009934627e2000c7e713e617a435680010036002400b802b09560b0c036801509f2174c12d87810d7e0144053800d0a49006e15287250e4622a200bc9f50fe100562a480250e4622a2004c0010012006a008c9f5005a1e1a004c02b001220ec3f889f50d5a14a449d896d0ff21fdc21780b302fe1b5c12d870d0d8a1afc348898680131fc44fa84090002325401586ad12da16ec00985d3173e17e462b80c9069226d43fd8451096627d403684d518d620140658009005625b43fd845109661ab42dd89f500da174c40280cb00020174008819f0a9213e405380528023029c02283850e4a1c8c4544009893a00540908127074a04944c588250d7e178c12d82670e2a24f4004819f0426104c36483ad016d002635685bb1a4200ac4f9807f0bca34dc3ad87eb13ea16bc0ce8055002600246c3814b08a225543fd84491bfe16844e986ed09ce13840318d71002212ec3ce8475016223dc19b8e13062205b46c7807905521a441b884391216118423940158d5a25b42dd89f313ea00ac000801308a21fec24e84d9005e))) (q (ReplayFast.packedGroup 2 0x1fdc3ab8215004603ba004c9ef12a2002402683b710362404005400d92020772002c00509da27ba002c7e7068a001400380030066003c47e89010016003435785b8801f000c1dd80330bd9002e013801f05860084275828d09560664329800a801b009c00f82c3004213ac14684ab03320f5c44a800b907a) (q (ReplayFast.packedGroup 1 0xe0158007000600cc1dd85ed13de1a8c006800700061b4c3f8802713ea1f9c4fb8033077617b44f88009000e000c36987f113ea001400f89f113ee) (ReplayFast.packedGroup 0 0x400183cb0055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080008000000800020000000000400200080000000a0100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080008000000800020000000000400200080000000a0100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080008000000800020000000000400200080000000a0100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 55, 87, 101, 114, 157, 175, 203, 219, 226, 231, 235, 250] 0x4000884080008000000800020000000000400200080000000a0100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
