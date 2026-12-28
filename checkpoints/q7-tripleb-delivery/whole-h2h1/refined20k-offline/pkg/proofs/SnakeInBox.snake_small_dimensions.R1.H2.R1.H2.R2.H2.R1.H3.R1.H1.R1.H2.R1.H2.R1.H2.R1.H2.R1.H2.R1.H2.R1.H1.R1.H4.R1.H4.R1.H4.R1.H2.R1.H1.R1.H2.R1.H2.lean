import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe95cb252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe6dc6250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc658523e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12781e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5d64234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12589a)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b924c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x73066)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10c177) (leaf 0x13783e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc7d8830e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb7d68236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xeedd63aa)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820c416811) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639471863)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe25bd24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe0dba24c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x107145) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x129822)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1341680d)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1161e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120810)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f460881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xca58d240)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c678c7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe9dcc252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10915d) (leaf 0xe6dc638a)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12789e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605408))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb4561234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc157b2f4)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdd5b3364)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e43b839) (leaf 0x1378be))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101e9)) (.fork (leaf 0x15e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc8589310)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8569236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x85)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12581a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x106a0b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc758730c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb5563234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e88c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x120890)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc024e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5618a8386876b05ac20f43b394361c241d6c9b5133d0eae509828d04f90ea633486d2874f212c5628848874b238c47281c88747275450d4397899a129a1cac8a91162289a1c4c85307110e4644a888f144d0e2e0cf88310713215c0e743878626070a1c2ca11099a026411c43818dba2abc36b437f823e04840e5437d938a26d4257437b8f02249c47f43738ffa20040e4437194220904531823c86df05b4390809909a608e20cfc82d033e20c21b6c37906ee070a162c7fb05890da61ec83678ff6221a1b1c35306b2072a1b0cec31da50a961528d0086bb0a9467f4339854a33f2193c2a519f50c961528cf8844b089460a4323844a304a190c22518210c661128c0e862f089460642338466301a184c23318090c1e1198c02860b08cc600430384662ffa11ac23517d10c0611a8be685ff08d45f242fd846a2f8a17dc23517c10bae0058bd885d309ac5c142dd84d62e0216dc26b16fd0b661358b7c85af08bc5b04237846e2d4216ac237169d09461288b42850b09445a0422b96660a141158b2485a70a1459042d1940a0baa04fca09013d0b363c28a168597220c565888685931e5c48a42c7901e0b1645788808587198c36d42c18c4a189c51342bb822a283215ccd150f32345a152ccf5000233da14ec7f10fe6289a14bca11056a19b4392428f810601e213dc8e711d2072212acb5916b615f211acbdd03be2f7a119cbfb17fa05b63378671142205b450c422d97d6297c5f64229982e30640c94225981207fc60540cd819a284a10acbc9178e29645ce40e79762039c5d9400b80162f0c5d88bb3042e002c134826b178608545b98b83172a002c135822f178608545e28ba917562e745c88b81051e2dc210bcb8714ae2e2210acbb317622da45268b6a80170a5c112826b170a09a45bb825516ce08dc5ab8235042e08a41168233042a002c7688ecf15cd002e0058af4842b0854581423384662c32116c22d163508a61148b2a842f085c59d4235846a2d22112c26b04d208bc11b825117322e6c5c38b8917062dcc5ba8b6916d62d8c5a88b4304f608ac1128b23164a2c7c5898109162109ee5998b2d165e03d413d429784d609a41178bad175e2e741448b9517062dd4147cb6116b2291c5ad4289973a2e1c5298b88850b0a1458781d116210a161128b1284f717ec506426b96f207845bd4269845e09545b2422f84d209ac117822b044a2cd459b8b2f16462c9458f8b13020a2c42135c251168909a611b8b5284ab09541288235168d095611b8b5484a32cf40018b3e846f2d2c0ec8b4c846b085c1178b38842f08a410b8b28845308b41148b18845b08cc1168b0a846708cc11a8ecf1d9a2b9211ac00b15e508ce10a8b00845f085c1158b26842f08a410b8b16845308b41148b08845b08b41178ecd1d962b8a117c00b15e108b610a8afe8457085c1128b14842f08a410b8b06845308a41158ecb1d922b82115c00b15dd08a610a8afc844b085c582822504523b1c7628adc8453002c5754225842a2be210bc217044a3b247638ade844b002c576421795f608565048af680172814574400980122a3c005421380122a34005420f80122a2c005420980122a24005420580122a0c0054007801229cc0054005800a28dc00341ff800a28d400341e1800a28cc0034003800a28c40034001800228bc00141df800228b400141d9800228ac00141d1800228a400141cf9416281c51141cb9412281451041c9940e282c50f41c3940a282450e41c18016280c00441bd93fe002a0dbc9f9001506ae4f8800a8353264400541a78f66001a0d0c7ad000d067e3d5800683331ea400341958f4e001a0c4c7a3000d061e3b6800a83031dac005417f8ed2002a0bec767001505ee342800682f31a0c00341778d02001a0bac67f000d05ce33e800682e319e4003416f8c8a000a0adc6430005056631d800282af169c00341558b4a001a0a9c5a3000d05162d080068287167c00341418b36001a09fc599000d04f62cb80068273165400341378ace000a09ac565000504ce2b18002825f1584001412d8ab2001a094c553000d049e2a88006821f153c003410b8a46000a084c51d0005041628d800281ff001c28c800481fb001c28b800481f7001c28a800481f3001c289800481e7001c288800481e3001c287800481df000c286800081db000c285800081d7000c284800081b3000c283800081ab000c282800081a7000c281800081a313dc00440cf89be002205bc4dd001102d624480088167121c00440b187c20022057c3df001102b61ee800881570c1c00240a9860a0012053c303000902961808004812b0bec002409185ba000203fc2d9000101ee16b800080ef0b54000407585a60002039c2d1000101be166800880db0b24004406b858a0022034c17f0009019e0be800480cb05ec002406382f20012030c1770009017e0ba800480bb05c4002405b82de001202ac1430001012e05b8004809302cc002404781620012022c0af000901060568004806302a4002402d814e0012015c0a5000900a60368004804f0194002402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7641e642399422105420c8238852f0aac14b42bd855e0af22e6ca13051a0a022e4c883154a222a255c4ab1435045608a81188173078405c44af895e286a253c4a71435107e20f8a188b8b1c9c50845c38e4a28422e0c0070edd16ae00087728b5323fc50b45a7923e28622d2c9191431168e10789f28b4300143da44f5922a28621f2c91d1431084e10984f4813b026c504809c813f026c04f42df80020b7a0a3c1df028d081610283e48b3f07fc343459d83b201e22cdc1d1005d0c2e002830a8843108450c442988522862213c427143110962128a1880e3000c038459983be191a11dc23b142108f611e8a10859f001c167423f847e28422cbc903142d16564828a168b27084c4fe45919346286a004c009140116064ce8a1a8aff23ec50b4579934a286a2bac9a1143515b64cf8a1a8227044c506411182222832254c4a9143509f613e8a1284ff09fc50945698502284a2afc60f141914060ec85688867184c506442d8c12283217fc60d14190b6e004850084a310b42198a2481830bfc0608bd1042a2f1c5e48bd30c3e28345d98bb7174209445c380cd1711085e5c385bd171103062af82db17662ec410b82db1762157c060825117462e2c16c851f04aa0b54142853f05a62c7451d8b1e842f2e745d0821704a103065c380c1171115ae15582828acf312c3748c4c822f045c50642c38dc20b0a2b2c86b10de289a2b1c98312b62b244a9453f8a7e2cc216dc2db177512f625e8e968ac312f474a455f85b62ef212ac25516b9147e28f8b6c8ab739c4739855b08fe28622aec47b08d628922adce71130a39ca2accd6706b635a22abcc9d0e6e327a2aacdb910b236ea2a9cc9d0e76327a2a8c0990a9f22cc506454d8656029419645498dea082c0e78547800a072a2a2ccdb055e33622a0ccab195a327464f8c9114e23222293c7231421108e1998a39065d0e5e42a8851144d0d961cb8a1a85d72844122823e856b284c0c8828b04fd0abe50982af056a28443b18a0c85bb284c149844e85af129c50d42898cda1b4a135c191089d09a60a8829b03a908d62118a1884670744293422f8d2e1a540e4422d900e200c0e442259ace0d946b440e7910a2b3c440400b845a15041128233046e2fe411a82dd05ae002c117826904d62f645e38bdb170e0a240738b89179216fc5ad40e796c22dd40738b89170e2f245e38b6916d6038c2fc8a0c81cf2e0c5b88b81172e2ea40738bbe85af0b5c5c882eb042a2e9216ec2eb042a0b745d48bc100162f6a2a0c229184508b661b8c350a8208b46134541846e2fd41848323060308a461042378602150416d8bc1046e0b745d5454197ae0b6c5dd8bb117662f545e48a5b178d0b6e11b8ba7174a0a24128c22b171908de11582d7172508ae16d85410a8a08dc128853f0455151612a8b5e8a83147c5b7453f8a7e2834597854b165914fe5968059165d14e6673800719d114de69180051a4914d669887d11a6514ce6fa88b51be514be73384671cd112f650b8e93097a3a42295ceb304263ad2174cebb00123af216ec2d7172e0ba428f826916e50b5e16e852b04aa0b5a295c51f16e108a61148a128573345c68a82b905f22862292c2391421148e64e8265193d148650d83e30786267228fcb6901362daa28ecbc7179218cc31681ce8523331c1488cc88a37286c40284fe8a331e0441a45178cc61b6228ac5ad0a56149a289c16d01361c7c11c43a987520722218ce4708623922288ca1712022b044814375841a28921b5c37506d6072a287ca1102c61372120c241142114364aa8ab512b9142e25e8a16895b12b450d450986c6072c02683be8a0f286c4ea88db1339141646888d30391064e0c98a12897b26cc25e8a1a827b2834306813d0a0718640e744ff935e232c4d244fd9492087a27dc247029e088227cc37f039600ec07044f7897e092c10e44f3818603140e144f187ea0fcc0e144e9869a0d4451f88c11419139e00280cf016e0c2a271c831158220ca09eca0d0c1a04f430444e186c60cb226fc8fd142d1376123823e89b708e411e805d09b309240e544d792d6285a26ac62f0c62289a268c929124a248c49381cf0c5218ac51344cf9c8e24ac72444c790da21c40e744b186c60d3a24dc95311aa285a246c6f1144d122e4b487bb12a9122610d8a43043d121e50982b10907061414044819422127411c44799b1e209223bc6350c6e289a1e1c81d078511ce2d9881d110511b639e8739144d11a636d8a950db1117646f88dd0391116e6288c6488b332741268c9e88ab213454e884682330464506445187aa2892227c2791425082673d82091cf9046e50682ab0235112e08d8a0c888f22cc1d34115941a292c08a409b8136164450644459b163682220ce01040a380a20dce9d083510fe50682b10229107654084ae87f70fec753441b87f63a92208c9251246289a207c91b143110163078a950c21100e2d5856887d3278c1f443fb9d42083c75143f98cda24521f4c66d0e450f7e40b83de87c71c3c38681c887c31a344af43df902a07220b9c15302e6073a1eec79914310f4e4e589d3144d0f464258ad3108909de13b8a12879b207438785b30ad10f2e40788af11150f0e40d81c8877f0d3c53b834a877b083c270409b8136164c50843bb94260ac414043b98502284a1dbc4ab14350e1e188830d0385)) (q (ReplayFast.packedGroup 6 0x284c05f868e8dd3275c46d89a68dcf072411785bb0a8608ca063c0c711051b8e2dc85bb039100ce02880328213233c4d340338066166a082c109020a10b233fc55f021e10b20ccc1990cfd1b8616686dd8af620b2367ca991069160e50686170b06157a201c58908051b3617a82de8d832754360435f86be072a350ca1305521a82142c6e1039d08ae64e873f193d0856115821505091b2e6b886c99a8e356a363ce47126e3922362cc4b03fa3132360c38908aa0e9c3c78585039d1af633183e502f21b6a213ca19046a29dc21346bb9c4e38ea093c2890cda049a35ccc4b0dea313235bcc7318f51ad664e8741193d131e6dc84c71b751ace0ab81431061051641a814510591ac662586ef18991ab64ea84d314311aae33689830512049e09386da8d5315cc0e4411d86fe0472353c59903911a966d88dc68d47340c1668d048d43067413b42f785ee0b7a34fc2ab04ed1a76715869b9c7e3942349c6450a660fec2f8830108360c8a347c68f14251a464c380088d1f0a4c243468785562832342c6890d160722341cc7b19211a062b985008cff069c425467d8ade14020bac4df02ea165233dca1304ee299413e4679941a185c2c2855e8cef12ec25446758f06270c41646738d320b72338ca110cda163c4f185268cdf117c01f832a8cc308ec530823c8cbf0aa4141465d82a6070a1f8c8eb14360fc44708a1882cf05340b3814682a705340c18146827f04fc0a9855e8bab23342ea465b924e24a40e745d58ef6175232bc2e505bd194e50d84bb0959192e1f783ed038507d60fa81f9039519263ed87df09bd191e14d814d03a917e650d89af119e15b22f6c8d711b207222f5c7910b5517a63e788808bcf388c71e45e59c4638da193ce151bd20c9a2f1cdbf1ba5178615c8dae8bbb36546d745db9b2a36a22a4cd6d1b0515166a18d568a73350c6ae45358a7214d2297cca3196d14ae63b8c8c897b31dc649430386063192242cc5118d507460e88c42864b30ac621430583a230f216acc2b18790ae615c85ed1b2d0ae615c85eb1b090ae615c85e91add0ae615c85451ab10ae615c82d5060a0c9468542b98572351216ac48505aa179c6674485862e179465c4317862e178c6524317862e17846474317862e177463c43178606176c6334303851e0c5c629428f83a20c0c61f422983b2004c1b6828e83a30bec1148c2c805f003c00681d100a20e1c01743db8dde080c2a440a387b6028a176c48505d908ae11585f8850b08ac5db82850a5e2f3a17dc22b05f614ac5dc4209841212f229fc53f097917d610485f48c8b14fc2fa46439c8a395a320ce431cad18fe7228e548c7b390c72a463b9c3a38c231cce1d1c5d18de6ef835c8c6336d46e6462f9b6e372a315cdb51b9518a66c58da28c4f36346d146259b1a3682311cd631af118766b28d788c3735946bd46198642353a29bc5371aa10a9666182a48c2733141524611993632ba307cc99195d183664d8cb08c1731bc641460998e23212005c00b18bd18160058c5c8bf32edc17d422b8bf208ac5c745f997162e8a174ceab05d10c8e75482e886133aac75743019d523aba060c0c1188d0b4e0608c44801703040058c48846f0b4c61740c18bf20c041918309018208dc5fb45f985a630ca2fbc2d318610ba675682e887f73a7c1fd44bd9d1e12f22face8d0979158674585608be33a242b042099cca082229fce63041114ce72f853e8a3f396c28f435d9be20d7219ccdef067111066f684410a6637ea220c4411c1117b66c085eb9ad617a66aa854585723502190cd11064114de68983208633343c18c43079a1a0c1a29acd0906090ae619285350a6e341c15c8d188a6f14dc69345358a6a34d2152ccd505490bf666982fc85b3334416c4539999a0b52192c5e7064a14e4665854519b914e629c8cea8bcf32d42f2cca10bc7322c2f0cc750bbb318c2edcc4f062f30ec181c22918510bee5e68284845314bc114831706062fbc5e582fa845308a460d452f976a14ae5c58b9e84ab2c7c12a4361963a0952174c36105d214ac75c42e985d23b021b0c3610a5e14ac75b452f85d23afa104c2091cf214bc737420984123a0a29fc53f1cee14bc736453f84123a0228fc51f1cea14bc735451f841239fa1aec35d0a6637fa1aec4411c190ce619c85331bf90ce62208e0a864f0c9c2998df8864f1104703432186420c9c15c8d20864f14dc69743218a6a34f218cc31906420ae468f43218a6e34b218cc5351a750c1e18383190572347218cc5371a550c1e29a8d38860b0c1418382b91a350c1e29b8d28860b14d469b42a5854a0c142a28ce4860b14e467942fd86ba0bf42a28ce285fb14e467842d986720b642a28ce085b314e467742d5864e0b542a28cde85ab14e467642d385a60c840608bf3060d0b4e1148c1e850b0a1418c830505fa2fc2142c2291839095616c851f04aa0b5414282d30a7d176646c86510e121662270cde51bc622621ecc8c107b228320d7c1af03620194270448d90aa2144246838889b7136c508407983b2026403c45d580021f0c3c987728ba7284c0c882dc8a3321a428c45178dc2145a2e8c1d9010201e22e7c9b1142d145623f895a89ff076405d809900f113f6123814f09fa13ea26ec1d10a29135627f8a1a82bf28440af84dc89a3248c49284d509a1100e0ec8402879b) (q (ReplayFast.packedGroup 6 0x30e40218567060a3154242845b18f6325c2a084bd197e329c17e8cbb06320b646a583071abe351c38d8d5b1b1235c43138d871b3e18bc1b08639089605323f8c7f1102622cc44388968fe3123c509826d005609cc409811307b2221c44b46619b3636cc6e38ddb0cc1012e509828b009622cc4098887112d1cc640988b30237225c443404b891e00ac5098a0d0096046c643404b892e123c0158a13008e36e427787bd196639645c480450e82204c6bf8e9918c2373c2518e8700960f64443889680972ecc506804b023230e4028873082371f1451f811a8e6315646a98d3f052231cc10a876718da31fc64a8cab197e0bf418c8d4b1abe35d46c485f71882159c62a8c6918f632446538cbb05b20c1c6a38d5b1ae2361c6cf860b0c220a9416986230c4e387c31783610c720534225c36d1b4a363c3984117941a045c51f844a805700ac018821c8fdf370c3edc7631bae1102330c3390eb638ac389876308821f6c6eb443f803e005c50884d9012e1982100cc4b04023132025ca0d00ae10fa023c04700960872020c041009208723f6c01f002e284415584da850b1b9414247e98fa21c8c199454f803e005c26c80b9012e153a3f1c8271052137a398ce1f1aa61c6c2ac8d5b1b1235c46ce8d871b6236646e38dad1bb6370c19c8dd70eb6110471587630e250a461488a1282572f245e3812b0e722832389ca171c3e389c72086430c8a0fec389841b0be21cc429947e1937a164a3efc7c70f651f6e6e18da51b591f66282877b0b55178e6b38a7f1ad10c9e2f183268faf087c1458a128fab204c4404045891e1f54022821f0516284a3eac48f04320a2c50947d380ae044a0eec8971119076e0ee8a3d03b51f2e34a898311be256a3e4c7ad03921f34440467d8e0a163433e45b78b6e2e2410a8bb317621ce405f8b9d05f51f1650682ab022d0b264c082c88adf16cc2b787050f511f0e0c5818f03851f064c187bf845e254a1b9c3730d011eee10c8045043d1ee65088c870aae1ede6488ca68f6b0b4c65f862305fa111418c862b1a960d846af86391aea18f46c486451b3a0fec6d887131b8e106c6ed85f1067214cc34ec75b0d3918de71f86368edb16dc3b642c7858e2a8c1e547b391162a8c44047b1936a1b7226cc24709b11ebe4bd8987072d0fa61f48a108f5b203440881c88f571f3440688828f5320442c685008e87327464f85530e86289a3d3c37705ca0c34366425182460494128837e8a8332b42a087a5990e324213bc27f14a209da3d1c65b07c910162028a0c89ab275426a47a185ca0cd23cfc1c309e6166a3cec22b0d6a073a21bc43714491e6e402868b912e220a26ec68b09b90f7614981d685f30be41ee43bd865e29d419640bd90b20ef205dc0bb017a070a3ccc3c51449037e3ad8e2a81bb037c06e82188f2715dc0e74439887224ac50c47918222293c089457f82a215fa3c6c8af10851e264ec89a68f0f15c43bd81c88b4b28642d38aaf0b491e1602681148ef3285c4d788cb0ef11dfe1b1832e8efb1bc400181ca8597221c16584e88ef316a4554859483ab00fc0ea4775943205740a3806380c608d2055c77b135e20d2053c0a70156108a3b9c7950b551dc6508823f149608ea3b7c14d053608623b6c89d11050ec61d88a24859f048c167476b919627544d34769857600b4088420b807e118c195420398963134101820b03951d9e2fb80c118b6316437d83248a07185c281405f83aa017c0eb4701913a2212030c21900c20872367c123024a28920a5c14b02ba051a349c89907b2222a31bce510a6617c230cc6cf105d156e50b855b1c82190c398869284ab0954380453f8ab61a4a270c55b0a7d0d862708636864f0d8427083268a3f156c28f444189c211022fbc2550bed14d63518534860f1a8c18343198d460c62169c6a30c3108de12a82d283a3095411b4043808609540e840c184aa030215cc0430d46095415c8da8860b010c12a8304862f010c12a8317196d0c0e12a804306050a3e12a8043051d0bee12a804305f5085612a80430429182e005860a8c13002c30445e184aa1a8c02185e08c8b156c32242098ab608222fac55b0be914ce2ad85328c770d8431d463986c218e219cc4e106710d762708de106b91d8e1b08e188eb70d8470d475982d2051a0cdca13055617320cbc1970336070a3abc16b047d16b62d68697046506960d181a503851d5622c8caa8e9f25844b38a26827b283407c853d02791d2e391820514491d1e4178abd10611d16404880b03911b7644b86dc8e8332741318c9e8e770d6401d83308a2b14544ad898314311ce65e4861f178d165e465865b0b2d1cd6509819d0e670aa413f47319ca2394c2678e351c751cbe3c081ce8e5b391c3788e488e57284c15580bf04f91ca644b85b511051c9e46785788e4b284c149819107711c8e1aa835714491c861b182f306a10e7e166839f0afa20b2047c08d011e20b238fc0870492088238dc5591ae91c661fd85f108361c4a293c5c3156e149a21dc92b0876286238ac96912b9181650b89af0ef6137a005c2550c0a002c61c86c480170b4c00543619c1e0fc4708425597d605445f6404386c2010c12a47139d620ba2380c237018116262dc85890a0100ce05f818f00651bfe0c886fd88e2115a37dc567184d1be6238841e8de324dc49a81ce8d1f) (ReplayFast.packedGroup 6 0x193c33386a682fb025c3f6409184960914512407b80f61f1c163407f812e045a03dc731141a22ac5088a13055600040488813094612742a788db13aa01fc03d8495118e1f3c46188d5117605f446281ed07b21f5434f417d80fe01ec0488813092a1274455854f1426000425188db13aa231c3e788c311aa284415588d900fe01ec0488813092a1274455854f1426000425188db13aa231c3e788c311aa22ec4c18a110556016433d82b505161f5407a875b116222a424082390d3205b450b895b0da61b641f2896702fa104246cc34f07b21f5433d47318b5e1cc246aca1105560d4c1ac84db09b2025c3b8836300b6087c14548c79426225c50888830b9216f450682ab0cf5231602b843f02be12c2461c37d116e269a2a7c8131186024403d88ab1422286424e84a310260ddc03a807f048e153c1b180970fda284a2a7ca110a9e025c3f68a128a9f22ec50c8a11076a22fc46288bb0fe6225c1238a1114260aac145827d0b7a1f541b488a90a120efc02c80f5142e153c29289af12c2259c126816d07fe1b4c36c830b02fa21641ca83d30c3223c42d148c5943222f44678a1691872834459882280c728640b18062914f1f3c45348c18f7a224c2e448bf8d32284c3ad828a848f284412381630ee122f6238851491770d4451f834c916f1c2438581c8915722ac4ec8813116e1f3c41489a7079a09ea45bc8b70f350d1e23e8057068d22de2da80011026276445583e3134e0f3413d48b5879e1e62455c9af142d1a1e343867a876b0ed450c43cb8f8e0f2a453c5bb10b522963f9843d12b50b163e382c4876b11f41da485d8492021c22046a39436233c42e429f99920a7c66340c18d46030444d8c408183030462c489b989631345368c388d4f17b43534137826e056c0e443eb87d61d6243fc8cf142d0bc617882de876b286426683b48cef286c1b6867690f715c4280400f8026003c50c864b099a05a411a40b98396136404580478082011c01580b890ef36747288db11c7e371c19c80de90eb309c1928c5518ae1b1461c82d484f309e45094873913220c2345c22d0d1521c64ef80088d3f1a7c509486f94260a2c227486d8fb615546e1454b94260a34279844e80b3152c02c8a0c90cf2864336898309e921960468218909b1e0430c47458712073c3c7884c8e5f1d143d346558eba0a222cbca17135e196c2cb87790caa1cba430c21f1492088242ec8050c21216e40788b31101213e64e825f193d2116260821290531f343e783e28eb7284c2278a5504fd18464d7875a8c1b18443068c9d193e32546448a71190d1fa650b89b109bd1d6e50d856d157615e231dca0d1762085c10a46398f7a1fa21b0c3610c750d761ae863a860f0d7431c42d985b20c1a11bc23718b11a8e0608c5a8c771d6c31d43218eb638b218cc3190d460c846a8482786323532412c3191a951fce23f8983143116c606685b11419134e4f484d3142116f606685bd14191f6628287f28f5300543d447a781da1f62393c0d901a61f3c3e0437381d60dca2cbc597142d1af635e8a188cc303b433042c9859228620c1c727143504f6079813c82cf060c0b3437b86f6285a114c00d045113761f687a6886f150c26e44319c8e3924218843684ef09dc50945d590061752168c2cd05a10c962fb8324879b15c42c683cc9047225c2d7888686071c14181454f8a9e284240dc41109a21d242f94819855e0aac293c5271421205e3e787cd039104664ea85788227283408c8a5502251f4e50682b10fa5205605a8a249013286c27784a8900f26bc50d43399bb60ce23fcc4d30af10ece50d88e907651fde400858b074d014e029859a8feb119410947f3839208bc33387030ec51fc650d87cf04f616023eac0cd05211ea632586cc8ecf233c4d7857888971ffc22547638ca216622d6c5430b59198606c87fd0f2a1f622a7c2ab06e114de4e08592892f1e3c35581ce889709ec4da836688830a3410e43678e0e1e22181c5730f510a4644b836684cf032406581c284ab1414286404586c218e2011ca131026225c011888707b2123c4598a0d00a2099a011c7671872008c6138045029a112c4098897110619843a08c6118e6182c12a8c6d18fe18444438d531c3e123c52e804700822e242aa82911afe125c74c8dcf09463a1c1b68da51b1e22cc5d9821505aa315c6348c7b192e15043098303194e330417e83190a6e11042778a12888339643de8d3f0ab2352c3118d5f088a35d43158d8906c2367431c8db11b8e376c19c875b1c561c4c3b184411bae370c6d68d991b0e35c46ad8d47060e0b646598cba860704ac6398c91097a321c181854f010e2e723b3c813112e221c3b388970faa204c45988868fab015c409848f112e221c1ec826714251d9e4598a0c8cc307445c48325042a2ecc3984255984e09540e88c5918b61b1461c8c408c4f0a3c181845b0d8a30e2242c45f0e460ef2225c8af0f8e1f52011c81300461f1c45788808047204c0118883112d099e225826d04ce1da2225c0410056044c13981188097387c33040239426123c01180410515008e02587f11aa6284c27787bd0ab234fc247849719660a443a08c6118e6182c02585b70ece31b463f8611054a0b4c311826d008e36e42fb8e591c3e2e240958045102635fc74c8dcf09463a1c0118731141a2ecc05f8057173a)))) (q (q (ReplayFast.packedGroup 6 0x1ca24e6c3db189927262b98588938f35c448c49c5943626d4385856c938300fc1ee4337866e0ca21a2c2c10cb50cfe19f8345084518de17480df0c6e106a01bc311006d1e663918798937716cc34547998f320cca2c4c7050b1126e650980bf033526ce6c786248437086c52e821c935b05344c849ab88b631f24d2c79d0a5d268e22d852a82ab248c0aa865a934325f4653845b0e82080a4cfc51f133b158420d499b8e9e256a1d4c22f0751266629588e2932f1f6c6a38dc31ab636b44cacd71132724646cc4991851606140ed498f84be00143ce498d829e0d8a4c5c8830b9228342d88486930b312c626820303c2247a4a7ccbb129d25f663e87b892f3001428e490d892201923dccc870f72324448649779b5a1fba4bac9d7105225ce4d789a692df32ec16c496d83960d8c1854965803a00844278203194e116c63e8c9080fb01f42ce4963807a0d64197495981be38fc72885330de10eb650d88b7075925464648714929f0b6449dc6cb12310cce1998a3d06611a6e4648a168d2318f406f869b0a7d181e4a988c9142d15964ef8690830323c441a41558aee138c0aa8565030217ca301c783135e05120b7ce4702de392227dc1a710690a6614c81d681af0a6c19d833d06c6045406b84fa8ad702fc146856a8bfb14f43018607127517ee29e85fb0bfa24ea4a3c4c5128b12d425745498a8a15223bbc7770ee5250e5088a1907d2161c24bca1913c6125c433494181e20e242c284468f231e44506493d812e072a499c933142d199e40b879a8b33199c2cc493b87120e9a22ac78f08a924e649c8449005124e62248a131272295415a49398e262832497cc39125d04a609485f28d97354c69f85590d95240e4818a188ec71a54333876290f7163443d492f860a24ba49bc3890aee138a2f5c77b0bd519d62bd8674926725ac2cb46f98ffe1be2497c45b0df6085a201c571080524b60a681c291eb285c3c088f49257120424a49278ef620b248fc6ef0dea073a48ec14d07d51ab635684cd0af1097e64e825f193d10ce281813d0a7a2a74219488d902e22cc446491b829a051a481c9e3059124063a88749144d19ae50c866b03911c6638c8a1891ab16cc33e48898ef61b722cdc7fb115e222201bc0370b360cf419748238be2106a40ac32b065e02bc40a47b58b5e22cc44447138ff622cc411468998c22352312c90112061892313c90112061ed22adc90306421a242ad421798c2085c313404b9206012a152c90112060a92314c9030e2514fe481853e8a9324042a44445920218a215cc9010889010e10b8042853f240410b8c61053e0ae2182c21706090c5e10b8c61062d0a3e10b828e842b085c10a445b98c2116a305cc610c15002e630800b18de32122f0c90118c2085c14f85e087f7240c1fd441b9206106a48cc9011b0d245e6308c6c922b318463449139202362233ac8a10ce919ae22e866b09e905ee50c866302f60f92488ca190cc624a41f2402f806e00ba38cc9e310cd1bc648185f50e3101960a781db00ca087a0b7c43b03c21bc20acc15902de137a436c9031c3e17746e4833901be21b4389457f82a216a456b857e921b32a4639852a83ab119c4b581d49217286c40285f88fd319443f4490584b6289232fca79065111fe0e5836305c20cc2215c7830cbd057611a842b119211fc4ae414982ba05240a345e38bc6354a481c90314323a644f28e9a92073a642698e9a920335f44098d7e8c133184636860891ff325c2a048fd82da134c488842684bf098c12f81ca90631fec44b88308eab28446448c950ea923ee01e8359077923de06f8e3e91eb285c493859491e7284c155826704f923ae27e88d891cf225c41b48e38a5e14d2470ca130556099c33d48d989b2072c045822091ab085c101812b0c4d231e639845918f61eda141c2ab03220a4c05f84ef050506560ca81a70b491c9615580bf0e49231650c878f0b4a069c22a483f91721a422d5c1c90f5a16aa120c4d904810bee17d8217970e2e2410b80cd1419068663e8c910ef906260c481a10b4920ae4128d5e8f0f22842bd882a8e730d8c12c872285f70bec10a87391765197e4498834833b067432f4671871220ec41f867e881f18643c384e287cb103c56283e484d728443ae86708053284c145826b1425009e0138029065d0dae6b3836b1ad1230e16c8ca719750a06509828b05010bf644b82fc90ef19b449042fd8af620da16cc29f05b10a9614f860d192e0a9465582d3197e188c17e8445104a18ac6af80451aea18f46c488770a7d14d614f853491570a7c17e4613853e184a426c29f0549212e509828d0eb5084e25b82128d43284c27786a08f7f26243df47b5853e32043068c95054a1adc3da4789901e1e2234ec4d3101e269a312cd471ac21fb430d8d890c4a36743158db1008a371c31e83390d3a14fa3f6cd610e350eb650d880507591d8e46987628d6f32ac2a085570d6d10ee21c843b03951e4e44c888310091cd633186eb0db51a86509873514a21a823bec459194d1a2670f8e2686bf10ec344413990ae04e442542259ace35a4112835e8df326bc3b5469f942602fc395827d14220abc33686da8d1310e43be464f810e038202eca11055608f402e85248a9f0e243a28587074d12762c5842c892b1e4c1c5448190a62132163c6f9143107b606a80eb0d12) (q (ReplayFast.packedGroup 6 0x31ec47f8cbf1156209461c82d51b9e1824306884d05a61fcc50c803f1d0e36942aa8e591422321c4818c911aa615643118d5f1aea244c222862b02f20b2450980bf0ab2286450889e310ce28c46438a1b0e4e373c1498d3f1d0e36946598e330aaa309c0e880c1122e182472c8699045e15a42c682af054e285c14b83e9099e04dc097818709ca034401f87f3107205ec19b8467016625743e888790f32138c25a8265011a11020c3c3a7110e11e470f862682f328d44a987d1065e0d4c31b89a1129d049e39586730cf628444ad869f055e278c23381a902f2049c24b854f066e161c44c83c9052e1acc0d58187036e0e520bdc8990792138a087ca190e4e00fc3f988b3021e283c34c8a35066e226444386010bfe1b4a087ca19128222cc508826b13c628c43ae858f0b86111c0bd8389092e17f408781370c2925663f98a19059200fc509895913c6284452c80bf141e1a644a98a350fa20cbc195833b067a29224acca130fe62864164803f12b202fc52d8a0f0d32254c51a87d1066e0cbc19d833d1491296e5088a190fe613d43ca872714a6285a52cc713141918de6cf8db11b8e18da160ca0d116622043e682c0928303ec4a04a498e26036c08a49598e26283231bc33906ba256450b42c1941a22cc443889511320cdc51a8a17045e2494491865b0b1619fc202876505810b2669f8da5187232cc50c8555184e074406089170c122e7417d887505aa2454640860d109a0b4c164866d142232243aa8cbf0e2629444558bb31aa6209434485591abe06843118d751976244c16c84450c56373c7438636859328646d28d3f1966309c0e880c10c12245c5ce82fb10ea2454640860d109a0b4c61c82d51d0e15543898dcf17661a2463e88ff197e22ac41282c913c6284464481a119760b646a387ed1ac2244c30d84450c56294431b42c99a7e32cc61381d10182245c5ce82fb10ea24546408c3905aa1c4c5d9868918fa23fc65f88ab104a373c304860d109a0b4c6d285550592354c2ac8d5f0c4635d448984450c5629246d285551a7e32cc61381d10182182448b8b9d05f621d448a8c810c1a213416982c91aa615643118c3905aa1c4c5d9868918fa23fc65f88ab104a357c6ba8913088a18ac50c87f309ea1e546e787271d0e396452c85b314b629743ec8a1694bb32240d08cbb05b21b2c48c8d9f1b62371c19c835d12b2285a52dca110fb2285a52cc57b14321fcc44b83e5052222a44588537142d292663984bd140a32ec16c86cb1232367c6d88dc706720d7452442fd93860bf2527c887149e1eca52bca13055619ea529c8d50fb1294645787c70f6518de2aa86cb1232367c6d88dc706720d7450b8e590c6d293e2d988169493396452449599c662864267863d1c3e256229bc81b12ce1d4429b4a4d8b62225c44385551a7e32cc61381d10182182448b8c810c1a213416988af1aa615643118c7d11fe32fc45588251abe35d448984450c56373c72c8a4f149a292c64481a119760b6436589191b3e36c46e3833906ba2922527c8970b62221c2aa8d3f1966309c0e880c10c12245c640860d109a0b4c4578d530ab2188c63e88ff197e22ac4128d5f1aea244c222862b1b9e39644be8cbb05b21b2c48c8d9f1b62371c19c835d149118de7198a19099e18f432283fb1c3e0c2431b4a4b94321c9c3ca8a4a949b31cc22c84bd194e32ec16c86cb1232367c6d88dc706720d745244a4b91aa1f6450b4a499d0e38cc50c8a17099e18f432283fb06120ba420d85f10a66394471f8e1f01bd291e44987bd1115291645986e3110d290e3de8a010e5227ac2d9822f08ba1dda446c8970b5e223251fc03f052616f413a888701ce019444c87d1147b0d8c1984a3b94620f8a2ddc8db13aa26d44d3870b0e1216ea51bca1911b60f3451887c112ea285a0c0c8ef030128d623388a51192285a519c7cd0cc128c650c89e30f2a23744334a2f8b1610122d0c78f0f021682293ca1113c6163c3ae866d0a4d21fe43a89148f2735cc48c419b90fe1a640cd45bb807e205c3c985c90b7622644f483368f2700fc3f988170f260cdc43f869713d1264e3658992945b0d8c1994a2b979204c45e349f58412147c1fd85610612106c17449c98f9e1f343ec49bb807e0f3c232833682bb105c20c8401081617244fa815c8dab272436a40cb81d626ea017c0cb005d1b562e488170e061d8c50b412d83f201c2087c12d021e1b52514c9691192256a50aca150a69288e0a884de94431f0c227413d827a073a4fac46713e91df63be8a10943f1f1c4f8429983ee0a6250ec3211c7d28564d1852e93d7225c4a988830e5216cc22e4689973a309c4f5845b000a1a222f7cd3f1aa615642a44129825217ba507ca13017e066a505c63b05f61a3c5ce42dd942613cc16e4a0985560a02503c9f1142d28164be8459194d280e24882189403224c3de888293ff0a9c1dc49fd8f7a27c450b49fb8e2a285a4fccdc71b320ce46d6835d0fde156a4fbccbf115510ee723843b1c9127d644c833693e7315448a4337866e0caa4f8c95715ae254a4f7c57109c527b6282822f12b521fe233887f12b527ae5ce8c2708b6085c358851c93d3119c12a8a1693cf0aac1dc46119436233c30849df812208724eeca130b92220c50685bd055615a24edc14d0eb1274619c8dc301be1f6c31449cf902e) (ReplayFast.packedGroup 6 0x22a4458853718e6285c34d852b12ea387c28a8e87008a259c4b087430a5e14d42f7804a8a6f19f4289c7d9142d140e50988970d321a5434b8a4f061616cc43e81c90cc2285a185c897149e0f643898a0d005e294444187d1102e076433e8571142e246c14581c309ba1ea4271848f0046216403283630616142227aca0d02421e1224bc53d05fd11e6040821888df020427f443f9b8e36946d8443385de0b7a03cc08500f1106e2c6868080fb024c03e43e991461f8218bc3170a690d066e38dad13a10b266d289b284ff1494018823e84db36946d6426b8712196c2d081ce844714742f041db941a03e421941ab942e25a43c184de8337224c05ac8b3110d02be05a80af0f7a2284509828b1315057e506858f1432278c2c1855f0cfe196c1f285a70cca1e3c28140b5943206ac05a803f14260a4c057819b0552373c69f8185196638cc50c8555184e074406089170c123964347856904ee283431d85bd01a213944598875058a221c0738559122a354c44c87d119020cdc198873b0c1a119c51a8353109a285c70f894b05a6133c31181db142e1f3c3e68a1902be3a1c45b86f882bf15646a98d3f184e07440608609122e18ec43a89151902183442682d30c4611bc5068a19142e133c70f83550ab234fc71985551cb202440af8a1713860c0c2c788170ca2137c40f844682bf1d5465f88ab104a357c6ba8913088a369431580450c7a19141fd830905d2106c2f885331ca238fc06f83391b8e36c46ce8d8f0fc6023425d815e83b731cc63d88ff197e22ac4128d5f1aea244c2228da50c56011431e81711b1e36746d88dc70672037c71f8e510a661bc4743849110ba28fa0d5ca1b13aa146c50b417189fa12ec05c415f82a2088a05aca1904d61c4c5068897142602bc0cd82a9030a28643f980b513aa236c0d583cb148200bc14582810266262c2de80c9093212843e8836902be10fc1b1834f05f213d42d3816d0a2605c4423865d0712000c0f740b594321a6c70f8d3f1966309c0e880c10c12245c5ce82fb10ea2454640860d109a0b4c0cd81db14a2354c2ac862318e631ec47f8cbf115620946af8d751226111450c8a17099e3a1c6e78e330aaa396413680af142606140cd82a902660a046d280af1482284c0c281e9016909b664488c719760b6436589191b3e18bc022863d0c8a0fec18482e9083617c42998e511c7e037c19c8dc71b4a36c2135ca1b13aa146c50b41db8336284c05782a9030a04cc0578a1303360aa40c281db050107c62d985b50391076e50988970fe616f413688830f56076c3e78a1913c62354525866a83b7076c50b41ef86c6072c177834e83b706a42ac8d531a7e32cc5ce82fb10ea245461381d10182245c6408755197e22ac4128d5f1aea244c64488970b7a1c4c5068a130faa22c445480af030a15ec743819b1766373c50c89c30a6e369469f8c2703a20304304891705f621d448a8c810c1a21341698d530ab2188c22285550c5628642678e330fe6396470f80450c7a19141fd830905d2106c2f885331ca238fc06f83391b8e36c46cf89190d960b6465d81a1042e07a448881db0a3a1e042bf41b790720bdc1b684e2833702bc50c8a11033606ae44b8a130516236c4c58975142d06a645787de8337284450980af030a28643f981ef03d2066c149803f0d1e15a40eb8a0d0b7a285c23388b30eba163c464895b0d8610b20cdc0af03de284c0c2813314321a6c5088a130e262834057818503d207c46d280b50516121a099ca13051609fa05aca1913c6219c17c8a1314a22e7417d8875122a1c4c5d98a0d112e309c2d88a4d04da0da4441821703b61f44095814f096102ce33485d8815f286405989d504d606ac0598a1911b602bc4608133141902be50981ab0516286405988db13aa1fcc0db80bf0592284c0d581b7017e00fc0d48a190166236c39389d50fe6034424884e5142e26bc0848a3b142226e40cd885d0d32254c3e88423065602d405783630122053c3eb42c98e5619cc1d58a1112a60abc41486bd128509ae28d8a16836f1c4c50641ab835236942aa87f3143202cc5218897079615646598c2703a20304304891718e631fc306884d1a7e0b4c6a98623173a0bec43a891518720b543898bb30d1231f447f84bd140a3304455882519760b646a387ed1226111431586cb1232367c6d88dc71b9e0ce41ae8e331cb228dc50b8a111912133c22c852b0c7a14bc29a85ef1b3636b46e187db064238fc728853304120fec18482e90836158428f8e4d1c76387c71341a9943202cc46d872713aa26d44d3870b0e1222dc40b8661142d02ce50c80b30fe6290a0c3c18b0ced04461a08343022104ce3de8777142602fc1498a010ac61c9c3e08699026e04cc5078569055e0fa20bcc45b097902ce50c869b0165049e46f89cf08b902ce50d8a13143202cc3368a110cd205b4164803f05261fcc52c80bf0e560aac06884e50ad21a6451a89530fa21f34197832b016a0cec19e8899148a1da415d83630d9e1314129823e821f22cc44387c911321fdc19b8821103e119c2ca40b394261fcc50c83e5059200fc1498a59017e049c50982c914b202fc4ac803f14321fcc08780b30556283c34c8a3512a61f44197832b06760cf43b480d6816734fc6598c2703a2030448b895918e631fc1648a59021e2ecc10a8875122a))) (q (ReplayFast.packedGroup 6 0x4fe025803f021e28d419b83c91b1e373c19f8d53015e309c0e8847d187231042aa87f31cb2156469f8cb30182002c5088c87027e02bc23e8a11009600fc0878a35066e1fcc293814302ba284c51a840b080210542358a7708f61fcc50382710a4e283405f8a110cda278c01f89bb024e1f44056832f03b21634181870506760cf43e1887d0b8a0aec16f88490e6e02f4367415d940e284c2938a0d017e284433689e3015a163440c867a8287284c50680bf0cda278c14981d70ad20abc40c82890db6026c2c3858d00b20f6c056811f0d26044a09fcc730c0e1a6c50b8c7f0fa225d470f895b0c1a32544b1832f1d0e259c4b083fb06a60d6c311825f057232ac4fb88251abe35d42b0862f008a04fc508866d13c619543ae858f05b214f436d85c302ee1234135814302f504fe5d9821505aa14d463d8c91194e25bc6a38d5b138e36646d9886d0bde238c295845b0d62080c35c81e104d502f624780bc821f06dc01f80af0d2e1a5434c84150d36285c09f89b9141a05743e686e3021d04fe50980af081610040938a170d361a640db803f0526106453b8a11027e140c3ad413f942219b44f18695082a1fcc50688b302ba1d742c7893f0f9a170c371813f0abe19fc160851112421e3c0b9410f92820b04087458381b203bc39740cb81a6032a0f6c0ef0e1a07b218cc613063115fe426831885a7184c16943fb909a0b4a184c3fb06110c061fd8300888b244c22245659226367a2b0c9131b3908de11b89168183030448b4537998222aa29acc57122914be0058626841f083c5138961142d146e40b86e68a2b1d7c2b245138ffa17aa20bc94714350f9606c87a686e7034c1b9439380221ea2185c7030ec50b663b2883e83430f9450c413788ce2292085c1a112f903360858136815b1f343e7857e809706dc61381d10182182448b8b9d05f621d448a8c810c1a32cc4268d3f05a615640578127015a11f461c82d5142615543f98e591b9e06a438989eb1aa628345d987d10c4600bc3448c7d11fe32fc45588251abe35d4489844500961fcc0db89eb0f9e1f343898a0d0352049c05680cd11aa144a066ca1114ae03341c9404b98e60a2c25e8e1f0eb628140c58cbb05b21b2c48c8d9f0c5e011402588e109ba1ea46c7807b1b4a3664743825a809702bc20581271c3e373c0228a130e262834145875b03161a6c50b87f313d606a465984150aaa39645088c8712ea14ac2b08e87095e160c2d8804b0a16120413e85ef055e14d435589a484b736c41a041b7824e02b434c8a130e262834145875a824f286c4ea851b142d02b661381d10182182448b8b9d05f621d448a8c810c1a32cc4268d3f05a61564057847d18720b5450984150832102c2aa87f31cb229446a98dcf0e26188c5068bb30d1231f447f8cbf115620946af8d751226111412d82ab0b4227ac3e887cd0f9e00bc05685b3024e07240ef81b70fe6284c2d089eb0f9e1f3405685b310fa1c4c5068a350fa2258c12d82ab015e105420b8419080215fc3b882390062026c1d38859048e25b20dbcc7308b2285c25e8e1f194e32ec16c86cb1232367c317804502aa25d425183850a5d055670f8e870b06363c6cc8db31b8e0ce406f86290fb6370c6d28dac815b168451a87f3142627ac3e889630e26283412d82ab184e07440608609122e2e7417d8875122a32043068cb3109a34fc169855914a2354c31180af08fa30e416a8bb30d1231f447f8cbf115620946af8d75122611146e784e508f611ac20a8417083210042058555072631cc22c869b097a387c28a8ca719760b6436589191b3e18bc02280ad142e259c70f869b0e26283401789eb0f9e1f343e88dcf0aaa39644ba8e870a6e19b44f1869b142e225c44388b10e26283401780eb03b221ec2b8830b0e3a062c3e186ab0db6160c0db8155124114de0e481df0b06363c6cc8db31b8e0ce406f86290fb6370c6d28dac815b1dc411c824705d600c4125809112da02b431c439394261c4c506802f146a1fcc4f587d112c61f3c3e682ab184e07440608609122e2e7417d8875122a32043068cb3109a34fc16985591aa6188c057847d18720b545d9868918fa23fc65f88ab104a357c6ba8913088a373c20a84170832100420585550a6e32241c28771047206846d28031197618ac16c86cb1232367c6d88dc706720d742d384dd03861f0c0a48363072625b22d3cd8f1b3236b46e187db0642169c74389d511b622dc2e789a68b4f3964314439387260cca017c18f005d16865098713141a096c15580af082a105c20c840108161a642818771047200c42d085b10501168650988970d2a293c1ec8713141a1a641558a5111061f44123828106c603d41df452f8d9a070a12dcc2703a203043048917173a0bec43a891519021834659884d1a7e0b4c2ac8a1314a2354c31180af08fa30e416a871317661a2463e88ff197e22ac4128d5f1aea244c2228dcf09ca11ec20a84170832100420585550fe639645088c8712fa32ec16c86cb1232367c317850313d628d43e887cd0f9e258c2b085b10b66049c0e481df0afe31cc50b852b12ea387c7438045006e160c6c78d991b6621b42f785350a5e327464f884f0e82148c39c825b12da0ccc056855c8b0712ec1b684aa806f063c01b457f8fb2285a2b0c7f313d61f3c3e68dcf112e32cc2aa8e59110e) (q (ReplayFast.packedGroup 6 0x1c4c5d9821505aa14d4640860d07f6284c506802f021e373c2728037000e11ac53b847b0aaa1564344889714a231f46a98c970a82188c4fb88251abe35d4222800f017a285a007ca1119121334155810b12de351c6ad89c70aca18bc013800f03be062c0b48a4f0eb215a411f83d900da07140e380b7066e2054512834301620452013ca11141a04445088a0d14ee1fcc72c80d703b20e1404c83ff02c60dc408b804900de0d8c19980b10aba033c273896d0a12009c34984670f9a1f3c4f68a168223044404c838681af035c0e141279b4a36c46e3833906c2387c0e184dd1b4a363c6d88d99068102f62b789c313921ca4529877b017a0f9208eca1103b20e1404c850502c604dc211835306760cf408e410f9426373c01b80071c6a309c0e880af08fa30e46208a770aaa39642ac8d3f1966030400582750b6e16f416a82c50a6a354c640860d07f6188c0878a130b7a0b1461381d1015e11f461c8c410b6e0b5429a8037000e29dc72c81270b7a0c0c44b88831392285a093c127017e1c4c506410f98e631ec64b854113ee20946af8d75088a1c4c5068bb3017e1a2409384bd112e2814441896f0fa2351c6ad89c70aca18bc08781df1236205c1ff83cd1c8e3a1c70f8143808a18f4322830905d2208c2998e511c7e037c19c8dc71b4a36c2093cd530ab234fc6598c2703a203040058c810c1a0fec311875513ee20946af8d75088a28442668c89142609cc2de82750aaa225c3898291110628345d983d90fa21a24085896f1a8e356c4e385650c5e043c3ba81690a4a03d404b84b0821f373c13380d789ba1b346d28d8f094636c46cc8e871b8e36b419c8dc306c21f6c1908628806f02bc50b8037135e12841f683ef08120fc43f98a1301ae0a2c227869912a61c4c506810f015b20a43c440379d0e02bc70f83f71c8e0fb41f7840708120fc40038e35184e074423e8c39188215543f98e590ab234fc6598a130182002c6e780370e2628345d9802f11c2099c0878215190e19ec16a82a70a6a320464a86b713ee20940b98d3f1966309c0e880c1001602bc23e8c3918821c4c5d9821505aa14d4640860d07f615645098409141a043c1f68e87006e0fbc4708c87192a1adc4fb88250c3a099c33d82a7005e192c6e78e1f142e0fdc723840707e2001c71a846b08f615543f98e59024e256c23380ad007e0cfc19b8d530792357c6c78d750572158431780450c7a14fc7288e3f01be0ce46e38da51b6102b669f8c2703a203040058c810c1a0fec6e78e870aaa1a244be896f028612b40bb84b7073612cc1cc80ac82ef373c2aa8d8f1b4a18920b9cc7310de31ec34c895b08ce05cc4dd803f067e0cdc6a98da507920f146c7855d0a460a920b9ccb3184e0744060800b190218341fd8e870aaa1a244be896f0286194c6c78da50c49050e1b682c8824f270c509867b054e07640178699045e113c3bd82950dba0bf41b68859095a12cc1cd80ad874228942ce83d501d21d2a053c53d0dad00de05783ed07de101c20483f108d611ec3f98a1309ca035c14580370e262834155802f0ad2192c34c8099093604dc12181170496024412280b10c7100de69f8cb3184e0744060800b142602bc09380ad18e631fc30683fb07de0fb406b849f1b9e387c1fb8e4707e2001c71a847d1872310453b85550fe639642ac8c87192a00dc6438a13015e049c0568c731b9e387c50b83f71c8e0fc40038e35184e074423e8c39188215543f98e590ab234fc65980c10d2a1a5c3898a0d176600bc10a864b05aa076429a8817045e27a44ae851312c2259c6a9813f007e0cdc6d283c9028500de24d81370fa21f1c01b89631aa6192c3118713141a2ecc03e821505aa14d463d86b7192227dc4128d5f1aea11140ae89c71ab6351c4b787b912ca268434480a712d905762b2862f008a18f4322830905d2208c2998e511c7e037c19c8dc71b4a36c20a1cd8f0a5d04fe69f8cb3184e0744060800b18fe18341fd8d530c46321c64a86b713ee20946af8d75088a387c34487b312fa14ac45488b112de1d0c6d28d4711c618ac6ad85ef008a271c6cd856504b5049e50980af0812043c3898a0c821f2844155802f070a192a06bc2670e262832056ca1707da0fbc1f887f3061602b406b8a170616270c3898a0d005e192c0ec8817045e0f943bd80bc81af126c09b8817006e076432540bd8f6615ec41c88e6815b16f41338303111a2832003c10f015e049c20a841908d611ec3f98a13009628d44dd803f066e0f1409f8007015e102c2008127142604fc025803f0526043c51a8415083211ac53b847b01ae02fc155872b0ad2062c056803f066e22642e486d50fa20572056c143146a1fcc0b989e3055600fc05f89bb024e1f44056832f03b21634181833b067a1f0c43e81150f220b7c42486cf046202f20b9c9f1142d050e1c2838702b9035e057847b009626ec235803f021e28d419b83c5027e102c5098899052611f43f98a0d116616ec2e486d5110e1f443e685bd0dc60cbc33480d702860a8c13884171449035e0eb8569055e1b6c36986ef0bf5001e303869b142e02443e8895b12ce25841978173096a1e6415182eb0486035c00388b30b1e14541cb844681af283405f809701ad05ce149885d131a087a0aec32f028726ec20a841908d611ec11f823900620d8c129824f0f31) (ReplayFast.packedGroup 6 0x27c42e4869910962832057c4bb011a087201bc037135e233c085403780961fcc0578007137611ec2358037021e04443898a0c8223284c149875b017e1a6433d89f1054e1f443cc410f89862512025c04b0fe628043de85b30b6a141438a404b8096233c4d7810b94260a2c3f980af000e1c4c506875b006e1a640c589530fa202b450888e100f61b32067c1850265012e6d280370aaa06a42ac8d531a7e309c0e880c100162e7417d8325015e11f461c82d50a6a3204306871317661a2463e8c970a820b4c3118cb313ee20946af8d75088a18ac0258e35112e043c44187cf0f5628346e78e871cb2001c0678a53142232242668365021612bc4b78a811a8e363c08840cf8ab2354c69f8c2703a203040058b9d05f60c9423e8c3905aa14d4640860d0d1231f464b854105a6188c65989f7104a357c6ba84450c56284c0178e8718e6033c145896f0eb6351c0c58e1f1ab619dc02289c71b1e159409386251b3236c400a8e471c921b1c43688e1087224d428e85ef190e261418b41119ab615844e38db113f1043e0d485591aa634fc61381d10182002c5ce82fb064a02bc23e8c3905aa14d4640860d0e262ecc3448c7d192e15041698623141a373c74385551cb2001c2de8a131966295c01789f712fa20944b78d5f1a8e1c6c6ad8445138e18ac2b28db11b8e0ce41b0855b0fb6370c6d68d991b1e00dc509818710dd001e224800681b738a471d8e530a66082418482e9133a147c7278e1f0bc9035e1a9833281a3013403840cf98e631ec25e8a04817b36cc6e340b79896081c62640ab9c9a27d204bc73904ae1c8a049c01f012e136a036c0fb01e21252013cc9d193e148c4824023984e238c18b86b5001f27346254007800e1fcc3de89fd142e27ec34b80cb0a09001e0578555006e043c00780270e2634fc6598c2703a20304005800f18e631fc30683fb142600dc50b80071c6a156408780af08fa30e46208a771b9e15543f98e59141a2ecc017821505aa14d463d8c970a8227dc412861d00da294444b8d531abe35d422280ab016e1f3c3e681111d0e02f4011803f184e074423e8c3918822ecc10a82d50a6a28342ac8d3f1b9e155406081d9045e14146d2813712c6108c19b833d0676036c1e48a491c3e044c6c78c870a5e024c21d40238386369416f84dd0c56363c2b08db101ae371c4e383391ab60d846a3896f019e119c4f68e1f0b6615c406f802309c638fc42b8116819f00fc2118337067a0cec1a98a490f4a268205ece871a7e32cc61381d10182002c6398c7f0c1a0fec2ac847d1872310410a82d50a6a31ec64b854113ee209430e8d5f1aea1114509802f1b9e1a2425e8a0512de351c6ad89c70aca18bc70f804502ba391c1fe8154816f02ac5098a0d176601b444b8a51184e0744057847d1872310410a82d50a6a00bc007828b142e31cc2ac810f08d613942aa87f31cb2034439487b313e2032c44183d90d3208bc12a89e90ad2277400083e512ce25844b182a7038620e405b80cf06da12ec0a1836d010a02f42ce831f02060efa0a1c07d00ca1dfa067c7b31072373c06740278e2634fc6598c2703a203040058c7318fe18341fd8559142211646448c95195627dc412861d14260a2c23e8c391882373c27287f3141a2ecc01782ab042a15a416a8699031614d450388c70f8e25bc6a98d470fda356c6d28445138e18ac2b28026827f062c4ed411d8f8615a208bc6430c8a0c2417488230a66394408ace4706be3922088c9af105202c2055ca13141a2ecc036889714a2309c0e880af08fa30e4620821505aa14d4017800f0516285c6398559021e11ac6e784e50aaa1fcc72c80d10fa20e1c39487b313e2032c4418699045e09544f4856913ba0f944b38961054e20e405b80ab063600f405e80ce8157284c0078a17141a2ecc03688970fa2220c39480af08fa032c4f487b30fe627c411783e5107202dc3c5828b021e1a642b482a7055e09544b089670ef6277445888a9070e294461381d11872310410a82d50a6a31cc2ac846b1b9e13942aa8e5901a2075c19b813f1d0e26bc24880ab106e02141e085bf0b8e15dc10e8a25123e09942e0820e819f02ac743813e817b0db425d808500fa01941d7821d0396033c1d840b7807e172c0bd833680db34fc6598c2703a20304005800f18e631fc30683fb0ab202bc23e8c3918822ecc10a82d50a6a31ec64b854113ee209430e8a0d14260a2c01b8a17000e38d4087846b1b9e13942aa8e5901a2077c0c589db0296246c0a68569190e0ffc1538e471c3e29446a98d5f1aea111405b87d1102e0f34743806d0d12042c4b78d471ab6271c2b2862f028502de5098897149e29441458c731b9e155472c87290196072412a877b07ca259c4b081d5107204fc74389af140615f441b406d807e1e6425a80dd0f7628f2007c5591426043c01b8d3f184e0744057847d1872310453b8dcf196615543f98e590182002c389800f141a2ecc149802f042a0b5429a8c810c1a0fec0368a1119121d5415589f70ad2209434c818b0c3a02dc50b89c313e21f3c3e3811d1aa6070c6af8da505be13742bd8d750946363c2408831088a158474388570c56049c4e38d5b1a8e25bc085806f08b502de0888a0c81632764084406f9896247c626406d817a285a007cd3f1966309c0e880c1001602bc23e8c391882))))) (q (q (q (ReplayFast.packedGroup 6 0xe3410c44438fa2119c221850c88171fa450b43ef8f2a16aa14ac7970f1900d643f80350815084e14a84e508ca084a0b3c3ef02cd168630d861d0bc6357a16ac2fb05a9166e0fe86de8a371df44b741dd8ff60772261cc4113e512ae4ea87ff134d10de15182ad14490bf641c82fc820b0364506875d0a3622cc0824413912e166a1c1c989143d0a464e4843704a9052664a8caa828f28ac4c740ff81fe16842d8833b1426286450d83ef03be04fc0a6818b029228440a382911432286c25d8a1305160f644598a0d0eb6139427588970a4e1f4440b856f0f76025c10c850900360b9c261833308260e0c25544358bae185219dc5b1086a2b4419d45a78f7a149a07fca131432168450d84bb07de077c2d889890f8e22bc07f83f710121f2434b89f1142d0f0e3de83c28b43284c50c8a1b0b42137413345a1941a1c4a2cfc80d045d07ce4b481f2869f24bc4cc4349869e0d243f984968b3b312c62686f30dee289a2ccc1f51359164644c8805110d161e1e388448aef260c43b425b8f7a25420e0c1c10c42096a2b5c891110d125e3e8830f13e110ce506865b04b6125a0fcc2cd09bd07ce01f84670865013e02781f903e512c62588a1a8abf119c22f895a82fb05f4508434785ea0d1a219c65f0a7d09964088264883b286c266841c82cb01ec219415382ca054a171c2e30865144e2898a18805700ac02087d28ab7008400e814f03ea26422a0c14f1459140e1a985028a7f119c01f832a8a5f25ec4b0895a844b354c11286228a4f221456888828a471964357451f8f5a06a222dc45b143514561a983590171144e4c1891089ab260c4a944358f7a1db207fc813035103e607e80f901fe278c13842338f9e08ca217c3e709a90946128842f086a1b3a283c6850b31140e17383308053284c2778028870314f4372838089ff030402985f71872282a01ac68d10fd00460628035002113f646e87cd12b90eb63e687cf0759116e467845a89b706144e044d588be0c3c37e43af811a0eba22dc9b108b50b7e50d880505bd134e22f803f0a99130e39081ca88db11b42cf44b79302254a258c9d502322ae42c041058b1e0412254c5bd0771129e509830314d226e224dc9d9092904c650d8131095912563ff88cf12e5123e3468340891b0adc02b81f289070a3438f447789a6279450c442790e60b34195440181e203ec1c487ff105d0d0e50685af1166101211bc3ed0801014e11b8c4b018207446138a6b18990046008805280d3286450881630ee201a4213424581da0912058c80f01610a860c8834282230a84088441b9002106a087c10f143501b607e806c883b286c20e84a688b7286c2c88ad30ad90ff61bc83fc85831d4c160424b849621fa08cc1191435115600d80170405111e010801d040507ae0b681eb0db1109601f86468843233c1e1415d859a0b940ae882c883326dc4de8a26882f1fcc4ad44159212210a205c96b068110261a78a4106a1101e50c842914c61092200c28b11f602e21a2c47d00ae0d141a343ff90b6015c5064241848228421fec08309fd025e1b180970117022c10d43f7902206a21f6c28b09f90fa61ec880f0f650f0e4b4850c876f0fcc1fa82dc87630a3425d8864875f12ec030434191920d021a5c4ef1425090e121835308450a7e14f83270aa9016e50884d90396122402d877085e30b8417842ef85ce0cd2028c8bb0696013402881cb05de070a1d0c2470a110e6e123839983960d8c17988ba872f0a6c4324371900a1ec21b2c9b1101e1daa174c2e914350d1653c834886871a641a0c98312b50cfe50984f30cf5065e50982930905014e0cb8052867b31ec3aa8c970d6d0cee3de8700823b284c149811c866f225c3fd88311072221a05ac5af01690c8e4b58954863f1944354431b94360f0c2b64317801a0db4042859c840f22cc10343099436203c283430394260a34395430188be1bfa175c1a50ad50ba626683b685bf286c4d785ed0ad90b660e180bb00f90b2615c862a858325c41f4409786a60d6404b42bb83ea07ca102c1ff0efd025e1028096854b1fec4db885508550a2636389370e59057e466815e84e7225c4954271871211540e7404789b2011c0e5409581520254210426194361ffc26a425d8ece286a102c26104ba072a092c125040905860b081f2814b0254052834c808f021c02342658b16210a12dc923124a0d1212bc16b0a49094e50884cd0ead093e63d87b712dd092e192856713e509161d2877280ff283408f807e8487025405288ba8473329c29b4127904a049a118cacd0f0d08ae6ba8444843f119c26f421d8f061f92107ca13019219ea104c6b50e82003a103c58f1091076e01f818b0c8d002645889e10ebe00220ebc95d12ae1a5c13d41c794260a2c3ad4023941a2ecc01141c58f3a000c12f41b786120ba20c6c02711c503ce07981da830f209c6af4037927200da011cc87142231cc61c8c27173a0bec16a802282ef2f2423b8bc682e7063448e40238d1214ac0114029942606440148a550265057e3bd877282bb142c4d784a882ab0c04191414b941a22cc0af41438dd61bb45134131950a12a2011c8e304561d040118bc9178e1474098800504bd04de10a82d4824f357c08bcd750ac1044e50981850e65044625c83cf0fe9042e10a804b8e262eca01bc7f3000e012c01b88930f7a) (q (ReplayFast.packedGroup 6 0x5ce509828b055605cc133827c8d3f394426781f487c325ac1f041798d121a7c0bc86fb042d1ace4b5868d12b51abe06f8641099e38d2354c51d07511a7e30a86888d37203c0d446918bf6230c1828a2b04bd036e32080da8d13321c6488a11118608242fd4249842a0922242c03f09091a1626b87548d03110c19444b19436203c46d84b08c7f191431f43218cb606da055c8f71ca214cc31787ef008a389c1908e3b0155123e4b5848e8c271d8445c8612877702fc1dd419b8ff6066a33ece590a6519ae3358712896f1f1c25b4415920e105233bc355078a0cd233ace1f0d7505566d2861d0d4a0ce41ae8d9902a904ee21d813b086119ae506868e895726d446d88b70955055670f81548be31a341c141559b4a38d46d68631067223dc320815503eb38d47298e3b0be105860fa81610395198631780bd060e198231fc63f036d199632a81b682ab19640aa40438d8a010a327c62b0d4a0114327415582aa14cc32a465d9c4e1972330c63d0672191447b81b71ca218fe299865a8a6b310429a4321864218fa32fc3211c81037e06f863e8cbb037c72046319b663722306cdb10c6111ee23d860c8c8b3a14322465b9d0a208a32cce870c8917d674385f48cab3a1c41145018afa14021f7c3ef039108763de821c8c6f1c1c31b43f987f2286210bc217064b0bec19245fd992217f46cc4043808627ca329c2e503e518a615c862e85df0d4c177449d941a22cc24e424b837e18a2005c00b049519466438a148917234424546339a8e183e2bf860f0ac90afe5e48633178d093664f824d1939028e05182be8c9f0ce47438690843b25a4449821c8c9b1b0c368895a8b8b278c2c685c48c870be41e842bb84fe0aea0bcc1790c2918ee1eb8d988bd731042f5461b9912186c5084639938e159231bc9b1016118a617383288c3b061c30e45619a8e158230dc9ab0c35189e4d581788b5731ec2d545618aae1582093c559024d0c5618a84568127284400b809284af284415b82568c4b1ffc4d346219422322422c8a148be317c4713461d8ab2045a127c459049d186e648861588b2230a29bcd470a6d14e66a4853887f3275c1fc461392fe21c22e0c3a9134604ac007407d819201f213eca13077229a413e4241942224f4120424985f61704613408b8492022a2d0cc390b41158608b85610c1f178c6ad41959072160a008c011038506260ca81891065182e44e87b48c1322642e44607845a138a2fec8c312750bee17d89f30a6a226c16a44cb898a132c39145fb82f2230c27f85f788b216fa2f8c7db0aaa370a2f6c149042a2ec45ce829b062117ae4f986c48bcb0b341c9414390aa050a25ec4bd0ea9173e2d1886310be073a2e2c811052916fe64389a28b77026c2c5858d141a284415585248b57324411c40ef81de27cc29a889b026d16860a48c410a6a170461381368b130c944d58567184d08c63c189c3046219d2148c60b05210d0e23d84bd0c1a1d541a140438292010a2b0cd770ac115966bb8564888b35dc222457f9aea15922b6c8270b41155e4138d608a7f20942d04537904a3582295cca90a6d13fe654896e80a7014c63f44d780a63202005c053001503060608c7e897b0304640447b8182002a10bc21709790ea610b852a864b085c63e42fb85f60c9210ac2fb0bed03be10a832481ab035407780eb13060ea20aec07500ee057220dc5cf1435100e2dd8a128623171450942ff803a16aa122c9690a7d0046188801081b30364122410d80b20abc08682fe878f202c2014213878e084a132c8b304c9057e3fe815e876b1c1420d42918c1a0a421a1c9f70afd0a462df857e8497284464484590c1d052610a85f6806700cc509410b9422322422c8148806b047c04480e0806700cc0e880c119660fec01a824b0215041604d861f068500d60058c810c1900ce14885f70182002c1498c27006632cc1fd85570c1a31fc6408c730b8211640c282a90c1e044c26b83b91912030c01a86a114361c1c22d8a16806b13fc2fb8c270b820414250815309e6285c01a83b4820b1c1c506810508f620742c487170ada233c50b44ff9436285c01a8a1902d6192c1da865c820b0354069810485230a4410a8bb109fe135a1bfc37f01c1135e65983fb017e155c15585cc852306440c28c3900a6002c65983fb0aae183463f8c7308b2183c1488c8888f7286c613827b08f61f3426b850c88f709ec23d4291842a2ecc6138a170ade25ac1484033862200cc65983fb0bee0304005800d0c1a320443f85c10022284a019c311042a2ec40198a128aaf321c508800b0c1e18342ab8c7318fd151e46d87268a8b205c4af4271928209c218bc013062d0e5e04684bb0edd00e61cb829b029e072c1bf8038882304ac51585470a3901c603881ca80ff283405f82ab00fd07060e0841087bf283405f84f4848b03bc1ef824482df312c62684550dea05ba283c7a3143111ee0e4864d0a0d0bae27782ea87af271c3c985e30a890b6e1eb847b05b50ed650c82f50769100e38784028ad722a42b545d7945e283227bc08d09ed173e4ec83e30b0101e60648078849b1cfc1268a108b8f354c2ac8622835f06bc0e94489829e122201cc03901c117160c283ba8b87047c32745c19872159c26145bf867a27da2ddc28b144116de4d78a168b57005c00f80b8871f24bc295438d871e) (ReplayFast.packedGroup 6 0x4ac01b863d0cb206dc32a85331ca2387c47b41958ff6225c46789af079a02c4056870d0f661ca40e48195081d088e14587fb112e059c34f820106d2220c13387d1068d07ae294853b04650596065872904a905761f1849a822b1f3c44b88170ae2181a07ac3e7060103c64e18803111101d6223841080db34fc4cb4005809a284c6c7855501ea31cc50b800509de39646e786c30ff601d46c78a131422013450c84cd01ea18b46598b9d042a31cc060810b13ee001427786c31aa6285c36a8d3f1056045c0be87fb112e26bc0368115090201bc123847b0632089415c8dcf1cb21c4c2aa8c891c6a03dc61c824918f63244126893b1b3202f419c8da51b5a387c055407580a228640268a11099a284c1238b9d042a0304085847b196627dc18c817d044a0ae43168d531a7e20ac08b862f08b2322471a80f70492088c63d85fc80a3280436f83c2806f04540788288800b059444b87fb14220134509815d117e2864266824702fa0d8c50b82ab0cf6083c2958133005e1f0c32583d903160c3425782d707420efc028850b00ea001401b416582ba225c0268a1914221334509817d0556083c099802f0d0e1f0c32586cf061a0b840b2415d9422090207ac04d142603d444b87fb0e262ecc6e784ef1cb21b0c6a98a19142213340be862d048e15ec2aa8cb31b1e38d45ce821501ee30e41248685068627dc11282b9142e270c118848100da34fc03781151056045c6d2862f0d4a0ce41ae863d02ba1554352833909c639646c78e35173a233c70f80ab1b5a366449d861b05aa0c146138bc9178e0b0435986350f5d057632c81b70caa14cc7288e1f11ed03d650c804d0d86225c3fd8a13142222fc266824702fa0d8c2bd82ab0cf6083c2958133005e0f640c587c30c960e1c17a8a1706fa0d441df815d090200de03687f3006e016407a828503d6149212bc5b10f8e104a120c7c70d0e104a111c0bd06720d743188da51b5902de6258c4d016e0dd210bca1b1352272c2bc41f585ea070a0b9c74d0a45024e00b8240809b15640b98a1b0ffe285c3088b9d042a31cc060810b08f632cc4fb83190d36171c6a9804d14321c4c50689af1422233c35685811a7e20ac1158459191239646e7855501ee07d450c8713141a286c34d81730ffe285c3088a13135e284446786ad01ee30e42ac8b9d042a31cc060810b08f632cc4fb83190b8e354c02685811a7e20ac1158459191239645d988971b9e155471a8e1f042e0a2c50882ab012625ac346850d117a1f441cd801b11f61b3c0dd84a8842f309c10b893b1a8e183c28e88e30a92366c330863f1c8e39240b786c7126a088a0fac2491b1e31ec08b8c910c5e230c49d8d99017a0ce41ae81f51b4a36b207bca1314220aac23e805702d6080412b818501ee0aec1d6c2f3068905ce50b8a1b0ffe0ecc2fc825d075a1c2c3d98729039221042c1404d94361a6c3898a0d0ffe284c50c830f0da211c42988a110556285c4d786ad048e024c3768363009a0d340b94427884e20ba1d6ca1b119e0eb2376c17d07351bae50d89d90e0e15d2373ca1b100a233c1d989c506e21b9c333404380860922373c77b03e114c63518a1686030c3c18045238dca14c429141559a8e356c4e381548d3f16c424345e58bca070a204c2f90811160646783c28aeb286c2c08ad90ae918fe2fd826d008a0ce447b86410d3e18fa192c325192102ce34a80b28d0f284c2d885af0d0d1b8e3f785548dbf16d42d985048d231a946d6833906ba18c220ec64b083918c63f78a1d0c8219640db86550a66387c34f426d84da18c22fdcda50c1909365d98a0d18e62e7434885fb049a230a36ccc27064a31cc0bc4679941a22cc33c46d78e1e042236ac34b0f7a1082126c305049a25e2010c01d00420582354ca1102d60aa4266827e869b0bd4186834c8403080450943a990521fc210bcc73176603bc63d8c91141a2e7435488c309fe001412f8a2b075108061458310804f31cc0778c7b051e085c2fd88c30402009a067c0cf14251aa60778c7b173a324446184ff049a1aa2367c52706d21f441d0427b91d209ec2da866688f7030423d46cb9b4a1fbc14f80da8c4331cc10a80c104920cf46438c7b1922284461c8c2705aa18846a9882b0d12351c6ad86cb0c1d18ce34c86b4828f28445d98a0d190e051c6a9882b057e18ca2b1c45d0ac518ce3678632857f0afc50843f98fde15521d2ca190b6a16cc1d283f903910e962da83a48b0b161420246d1900a2534065872904f50e962d983a48d9f351c36743f98f2a0fe2367cd531ab61b3a28ecc39173a309c16a851c8d9f15644e3424194220aac00e801f02fa298c12046cd97661702344cc73049231ec61c8c2705aa1a22365c559138d1b0e3fd81a88d7b24dc0e7452b8ff6225c3898887141a16f452b451d93461bec28e42bf98e62e741248c7b190e324461c82be828f31cc5ce824918f6324410a80c1067a08e42958147071d18b612386bc8bef08e42fb852a801f2ecc2fd817917922f1c095862d001d1af60be836a83eb098471a85550fde287470f864103ea18fa35bc8cf0d650afe15f86888d6b282450942bf860a230c0a3c2bf028d106e13d841a8a3b2e7428e89a28c4308e43a082390a561ad400789a28b83284422c8c8918e62e7431088e30a3b1ac41d485c101fa147232fce290cbd))) (q (ReplayFast.packedGroup 6 0xbf650b8e1f099e037c32e832085730c0417e82b8853b283430b8584849b14e431d406d8aaa363c118806d069105fe2aa81068253285c70f84cf01e323dc06f8320800f0014003848f142d001e50b8005119203c4003830b03e21c9c1a7400781e2270c00288c914261c4c506824d1436225c4c18a1102fe096c39383a10fa21f1c3fd86dd0dc2001c09485b10b6607c431989ed0cd2157c47881a112c613343764129938615ec41887fb01e20014464811b066e22c441e883b02521d443a4871106ea0dcc1174129938615ec41888510ff600144648983053a04a440d837d12550e8600280cb0f8105fe3898a0d1422284c15589c3000a232444b89830af61a1c29587fb106215ac42a88b1117e033c1a0852f0e9e240400281290be624ac0bf8734849b225c00288db0e4e1ffc002857b0956093450b432185120c04190438f8b361b4a182c0df0cba0c12161c517152a0b0a1bec66312410db635d8e4d06d90dd642a88510f5e266a1b6c64106460db214ec9bf05390ae612a8e4d057206da1b6c2b904aa06da1b4c5af078e199a1a8cda5038d0d3e1da80f10fb100160028a0d0e25082611c82090bed0d2650e8641053e06dc32a867506450d1e352829f06720d1c0db400f98e6003a182c305060219921a3c8f706021952197c5a1029217aa191ce530cf90c1672885f48603394433e42fd9c4e179a174cd490aad0ae672c899e853f396432c42899cb2191212ace5909c108ae115860c838f111430641b5857218320bcc22b0c55051e115862e820f11143174103935623fa07ac3d70ac903a61eb8d9a810b271c6cd400f801e05e203ec41b143501e63a3842680e3107450d402180320082026c2551425010e27780f4801f010c2c44005943201c45088005009a003c50984dd048201e2038ca19009a01c4509800f01e901c603881470c6e285a038c147009a00140078a131432137450b88cf0d3622fc038832303da205c0ec807880e312ec26e80db005e0a2c0e3818b0f86099c1b6820f00fa021418b810301d20d8c10c8107069206d40d682f300e101e63e181c6801f051c0268a19000a284c00784a309421374508807903d5003e0a3800f0c6e285a007c04d1426001450c84dd028e1284251800f142201e40f5c02f027e070a007c147009a0d2c50b88cf1426001450c84dd005e0a2c407800f0d1a07b419188290f9a205c0f880aa801f051c02684910946001450c84dd142600bc0f58147142e003c24d41eb851601f449687ba81b70a2c0328061010a1f0a055c1d90b1a070c280814d1405003e50c804d000a0ba426e8a131c3e309c5ce814702ce30e416a85591aa60854639847b0696285c46783c31a7e32cc1fd862301820bec19e89f7105608ac63d880f1b9e396471a870f0e1a20a428687b30512259c4b088a911622ecc0078743127615fc2fd804503d616f417e804d1426373c50c800505d2137470f85591aa62e7410a8c7308f6051c1a58a17119e0f0c69f83fb0c46030461382fb067a27dc415822b18f630e416a800f127615fc2fd80451766128c1458e591c6a1f0c03c8085190e008c5018da50bde06b46cd8c4b04da36b419c83f911ee036c14f8a2b0aaa10ec05542fd8aaa1ad464380230bde366c136833911ee0bf46138b9d08aa28ac2f086ca85fb10ec0558da51b5907ae0a3866682cf059c0f54009930e0022174c69b028d0b06233832e857f12ec20183790261051e5098a19009a00140a384dd09760a2c09883790f861d6a14ec89f12ce164a0a3ca17009a284c50c8005031a051a143c56f050d013e0b5847d009d051e0a38a11061615bc143428991661d742d7858f0a4e1f242a184350b590a1e40b87fb0f661ca40e4877b05fa0f9212ac28713fd06360178289093e04fc1b64147809a095450984ef09ca13ac1608a170d1a0ba44b58dcf1cb200142aa87fb0e2605943e880ff028e01341118a18828f15646a98d3f173a0854639847b19660fec31180c104920cf44fb882b04562ecc0268005142e38d450c802f053a369464382bf028e18ac49d86a506720d743188dad1b3617bc18283010032006c51588fb0a120e3c23183d503190c16639812b0e820d3a180c43b0c7a19640db86550a66394470f88f685832864002804d142609540178da5051613bc71a8cb301fe121c14e82c085d3122c1e182d711a607c216bc89d0b4d0b062ac8d53173a309c17d821518e603041488623067a27dc34481870456373c72c8a170aaa1fec389862b00a2008c69f893b0bde18846cd8690853b0a2435a818b06d90a2625d82e900f2192a12ac04d142e284c0d4c4ef07ee06a42cf838284830de403c41eb84ce08020aac5b50d2e07aa002c155000a285c2b787fb048109364e189268467154c14e898e82ab284c0268b9d042a31cc0608a17046615546d286c30ab2354c0028d8f1c6a28641118c39049231ec19e8dcf0e26065444b87fb176603d472c8051196634fc14889f71056188c11581170c56055400783050256387c01b864e846708cc00287fb0ade285c120c0f113921ca43ec4233800a01345098a17032a13bc3fd80511a7e2e7410a8c7308f603043898bb3112e373c72c85551b4a1b0c2ac8d531b1e38d450c8cb307f6188c15c862b044630e41248c7b067a27dc41581170d4a0ce41ae86311b5a366449d800f060a) (q (ReplayFast.packedGroup 6 0x133c0fd868900461b2470f80e88193001450b88c90641025e04b8a17091e0012045c6270115025e0388559173a08540038c730182309c17d833d142e00f43518d8f000a284c659828b052227dc6e7809704021a7c064855504ae0b5c6a982230b8e34fc719882b022e18a46d286a506720d7419b40c9807a285c00289d7100a26bc08488290f35025e04b80e30aaa2e7410a800718e6030461382fb067a32cc4fb8291142e00f43518a130352171c6c7855901b234fc6a9882b022e18a40ca8c3905aa373c00284cf01921a5470f8045022a369442988570d4a01bc19c86270042022c4cb40c98aaa2e7410a800718e6030461382fb067a32cc4fb8291142e00f43518a13012e06a42e38d8f00e2156406c8d3f1aa620ac08b8629032a1c4c5d98009000a278c61c82d51b9e232426783410a5e259c70f80451b4a1a9419c80210fde36b44ca86c90db22f24208817709a21cf442a80c881c7001450b88c902be0e82064c9b70b45025e0028007142e00f403888bf1c3e2e7410a8c730182309c17d833d196627dc1488983145234fc29f8713176615546e785591b1e23242678195096e354c41581170c523694352833906ba00843f78dad132a1b24344809707b214aa04bca1305161d6c0c58c27173a30e416a8cb30d121b6452b88f3178e04ac51580e503dd024600384bb007a001450b88c90e32025c204408b8c2a16fc27f40718e26283201ec005142e123c01e40578ab2387c03a403d800e284401e8a1b025a12ec0458b9d042a31cc060810b08f611646448c2705f61a0c11c831900e205ac15b8005142e133c5098cb30402033c2ad88c31b9e0dac2b6833b1a7e14dc0c68e3300ae00f450d8a13142205ac03882b7019e06a450b40579aa61b246d28e1f00e900f66d2816b00e21a6c02b8559173a08540038c730182042c23d8a1108b2322461382fb0d0608e418c85c71aa60014407812d142e23245098cb30402156c14580c911860cec6e78113030e34fc3648639045605fc19c835d007a04642858515012238cc07b847d069a10340f540918252001201ec0c9005e0a2c02b8a11056e12ec251849904261284275851502a6070c1c382e505c608dc199817108c60f0401e809101c608f20bfc6a50aa905ae5068712825b04b4038816b067608020b5c12d141a16bc0cd412d942e00140968260827f0ce40b5412d9a7e2e7410a800718e60304085847b05a632cc4fb853f142201c450982a91b1e11646448005051606146e783b9025a16c434188c30ac214dc09f82c51aa61564364817f132a36942aa82231b5a1a9471987ef067228741ae82b8827f1c4c506412d942e00145ce82fb03ae309a038ca11000a260c50b88c900e2254c393813f0d2a18cc2d8868a80e3001450b848f19661ef43e38c27000a285c0968dcf027e083c1308007142211646398c89173a09243418cb311860854060810b047234fc29b85591aa61b2431c826d0672284c70f847b063215b400281fb1b4a38cc0e38dad11ee15540228070841f34fc0038a1108b231cc6448b9d04921a0c4618d530d9230e416a8559010a17bc38986cc83f7090401784dd0c9607aa09fca0d0e2504b670f8007142211646398c89173a09243418cb311860854060810b04721ef469f85370ab21f1c6a986c90c7230e461382d508f60c642b680051b1e15540bf8995017a0c1c6e7871306722ecc2e085ef0bba1fbc10783271b4a176a01ec359007a04b2074c6391a7e17bc074813e83ef1a941a3416b86ba0d22003ca17000a001c2b7830b1392058646489e30e4e1f0428683ef0f2a23c42bb40718fde0ae2027c045132a0ce46d687ef0043037c32e8304800f28445098071030a001c154833b0501001e0028a17091e001450b88c9000e0c846a940079426001c038800509620dcc50b836d004238cc6598b9d042a309c17d83431a7e12f44fb853f0d8a0d3c46484cf1c3e373c2ac882b0e262ecc6d280750d92186c147851306e9008602b818509ca13ac50882a908fa05ac3548253009e00840b0848d06c606a417382f303ee07ec1a284e708a10dd62ad841086db2834389434f942600142588a1706ca1c2c384869b142201c415481850502205c4078005142e16c41a7836c864b18f419c832486e701c45088a130552033a1b6c81713aa23242a3850d0f820fbc3ca88f10b490d3e509818514220aa423e86a9009e216c44083ff141a0f641d68160868f011419c80f0866f285c70f84cf01be0c9647b8305853e0c0432a81b68573285c70f84cf06d9083e32f8a171c3e133c35782b880e30014038848f142d075e4c188c90d6501c603880d98f7a001416b85b30b6a158c22e86950a1a1f741f740758c7208ac022863d0aaa0d1a038c005142e23242678e1f19662e7410a8249068612f44fb8d3f0a7e1c4c5068dcf1766309c1908d530ab220ac06c807501b2284400284b10e262834509802f000e063403840759c66144c03a86c90c7215540bf80450c7a0a7c0db8655060223dc19c8da50d4901d661c8b9d05aa0924644851b0c3601d4192413f84da0ce41158dad008a1b8c18240d9942200142588713141a285c4648a13005e1c9c155898313aa0d94059870b116e205c0eb80010f2a036447889210b4a05b41c2864b027e070a038ca130556083c0384321800a1c9c25b86950a3d) (ReplayFast.packedGroup 6 0x235c302400f942e003c02a80b31362236c02e880f06ca0d9c3858a11102e018c3e08a3280c713bc14185d3141a16f442d4055942e019c233800f00aa22641e580a7005e0a4c1e48805017e025c50c805d119e160431b896b142213341558a570ad213ac25184a10d32062c03480830fa21f3c3e688b7092a026450c8a11099a05b41b7827f038601cc03140998bb2291440b807f03b207d40314083900a0f3c05f8a190c121a4c4f8807f07be1fcc0e5839905e60e1c214809904a21f12033ca17001e019c3e787cd116e01743e8805511320f2c053802f052620144da80bf012e28644678637092a1a7450882ab14ae15a425184a10d32062c034841701061764205836f0bc9020e522881700fe07641b181c3117601ce039839280cf003c04b80830a19015650b8067014e02fc50c805d001e18dc0f98a11059a01541b840678156284400780670f9e15bc22540ab942e029c05f805d05560a4c2b48699001e295c2508a19099a019c3e387bd0fa220144da8097119e015431b841700d21c4c44b86e100fe1cec1cc4067801e025c286808280c722dc01f8a1713622864031836308460b3441681450ae60c7c35385a906be23f2031ca1902c6018c0338234814f2834389406780ce074a04bca190086017602e86e7142d020e13d889708e50176007880f0792285c22d88cf1362060c37587090e1611dc5088817052601740078725141a229c06c405d8a1a07cc17382e500ba203c45987b280bb283403f80bf13ce1f0c041809900ba13e2044c63906a205fc1a3402d88460b340a2400f812e284450d802d1432003c07f8055141a1c4a02ac2ab07fa137408e402d8156285c247803f052623244c18a1b012e284400783c904b61c9c0688055005a286c055800f012e284450b80d111921c9c34a80d8805b0d042af849703e60ef4172802d141a00fc14983c904ea036c053402d80be0d8c01684f303be0362016c089141a22cc149856901c216bc06c861f005a077c08682290f3d036e0418229020a038206cc7ad141a22cc2d780b50f92177c2eb40558156286c00780971422285c4c1825b042600fc14988c907920154055800f142e286c04b8a1101a2283445988c90e4e1a5433987ad0b7a221c3e485df0bad01561a0855f092e07cc1de82e506ae0d5406c84370966131425784ad06f2029c0ea805505b9034614980bf05560ff405383b8819f1fec4a040a791920f243e186530541025e50b830b050d01b637280a6801f02ac0688a17001e1c4c4e18a11196619ac61c8a0d176602fc15585a1052615a43fd869900fe01b43fd803f138625ac0dd8897046212040b281730dc21af43e8820480db309c04280cf0c35003e38982930aaa285c0688a111b1e02ac6598dcf0cd630e45068bb3017e0aac0a485a1001e15a43aa83430d3227dc1c1856d1aa6156430e86291c3e011403686291b9e01141c185591aa6133c04b8d3f0d92265405e833900421fbc6d28dac80db38d46d286a5067201b206cc27703160cfa068ca1706160a1a067c6b10d7209ca058cdcf0c4618740da86a5016103266e78629017a02c2056c121015902c602283248157286c27780ab07e60fd4229854a815b00ec1ac80d08157286c277830f08be064422b8938812f260c12d4091943602441bb82be8123286c25d8130810b012c09b406580ca1682038c3950a9d01963058bb280af0014258800700521c4c506404f8056001a01ec2af029500ae509828b03221d6a013c1a504f1008e70f86ba801f0cbc26b4007800e1f440714007807a001450b800714360c24414870f0e1a0582003c00f000e285c0028a13091e156a003c007142632cc01184bb001e213c223803d000a285c4648b9d042a31cc0608c390492260c247866d067a0a442ac8c2701b627dc6e7828b07da0b5426e8065190e1a247198e1f0d320a844d1856d1452238c69f82e90a7203d41a88045019206842f788ef010a09b419c8337015a254a011c00f0046285c0028a13091e156a011ca131c3e003c0118007142e0014247828b004e373c2aa8cb3173a085463980c104920a4419e89f7088e30e461382d5011615b42ac8d8f1192133c06483c31aa634fc6d281870c3a1b240bc86a5009d009e0038a17000a123c4c1803d1192275c40289af021220a44a98699121a22fa011ca0d0e25003e0028a17091e025c038803d000a001c50b8a130516278c00782b1030a008c50d8309101e20a4254818306221db41f4885b0a4e142c015889906c60ccc17282e70b32099a011c00700e2025c064800f015638cc5ce821518e6030461382fb067a32cc4fb8d5314260a2c34f82d71a7e20ac6d282b1019e13ac6e78487042600bc14885c7000a285c46484cf0a260244011805708220f5408086c91766009a055ca1309ba059a007c03d142e00140078a1b06121c3c386882902c1008e01e8005000e285c464871905f219b44c181a114621c9c04b8071101e0f8c05888ef06821f2c4f688bf074a128c25086570155003e5ce8215000e31cc0608c2705f60cf465989f70192354c50b800511920f0c69f882b0e4e01c450980971b9e30e416a85590522171c01e84cf0e26038c5d987cd02ba36940118e330a26104400786c91c3e01d2011cb9d042a001c63980c1184e0bec19e89f71aa634fc4158dcf0ab20a442e38005142e)))) (q (q (ReplayFast.packedGroup 6 0x20144a0859680cf2864238839305ea0c7444b82ca80830c3c06280c309e209bc01682af06961bf450c8381005a20144a08932805b0d2c0598191076e117c06180f7062a24e2013c27d04ee068c279402394260a34013401589b20a6c24480468027008c17e8e34801b00340028007142e098438980291419003650b800d143600b444d800f18e6014c35c86b1098e159c1458c2703a2313462586f30dee111c22a88cf00261f446e788050b021a8c3e3825d1a7e2844644810b1aa600fc22c855901d232cc4fb882b07120984042821713a638d429a83910d06230c3648639020e00541e4812b017223ac1ce81bf065500562ac8a1b135e1ae435884c71b1e20d44ca8781017a261419c835d01b5004e016800d1436233c2868967189a312c37986f7100a0974009888f07a5004e006802d0d46284422c8a1b100a097423b8c891b9e108469f80330ace233c286846702de003c63986b90d62131c1458c271136111c62585c9018e28345d9863302fa0cbc071838312a632cc4dc836b040608943418d530fe6260c0c581ad0486230c4158e35070e1b242378639020e0e346c78995017a387c1a3400d942e010401f802d001e1ae42238c4d18961fec006820307b60d8c44b805101320f2412583b0801b1ae4358803f0516313462586f30dee1fec1c480150026003444b8713141a01fc16c80e514220de40bd80091256172c2b58418808300fc1458c4d18961bcc37b86b10d7201043e887bd00ce077c44b87fb07121c4c506802f038601bc07283c902f624ac2e589bd136e0e5408d406f807e1ae42238455189a312c1ed847f07920262033c04100de1ac435c806709ba0e2408a40678f9e003c1c480d9022a00bc033406f94321f440078c4b00de0e5c1d881bf013901be3e7822d102e15c43e681f1112e221c03c8a1911921ef43e8803f0516313462586f30dee1ac435c811500e201bc20c81bd1172062450681cf130a02fc0a081570a9a0a5c0d8856880f31ac435c838902f501c6416819f059a035c4c24067872e070a020c0b7007e01c46a9800f05162b5c4b48d3f0082159c44d800f18e6014c61381d1196627dc19e80850a6901064158067011a0f241cb84bb03e604ac17280410405019e6c780711aa600b44b480e912ce2b5c2338e1f02de156401f8dcf001e1ae435884c70516312c08b8147008a032c34c818b031e06b43e18953070e260c4c38a191c6a192c31e87fb07123694352833911ee0c0412a81b70caa26bc03d807905e215f4101898500ce088449889cb04c6173a065c7fb0ace119c01f864704d2032c0688071070e00b44b3896915ae119c6268c4b0de61bdc01781c3000208bc4a987f30486261444b87b3025a26dc1ca40d1941a225c2e440b78ff600b40b240718f8e032c50b802d0f8e01c440183e50fd61eca038c989045e27c450b402d816e01c405b804314321fec2b38191005a285c35886b9007e23240868941039d01c60148a0c805b02dc50b84ef0ff600b40c88c4d18961bcc37b86b10d7210bc50c807104e22832038c9b7137a0a0c0388a10816f285c016825d0ff500b62b38191001e0a2c223845508be00fc1878269142e00b42b381910516285c01f800f088e115405b80d10ace117c0c880f7061e285c04e8477189a312c00f83db0262142c2db8a1b09de12bc1f982dc82630d4c44c8a1708be0c3c09887830ff60512098c423059a1fec0a240b7930a2324086850b008e278c508402d9432010c50d88cf135e1ffc4ec8a11026200b4324866f09a60b344c280470b520e740d38618805b0c3c3ff856703220a2c50b89af08be233c01f8269001e111c22a80b70262285c4d7830f007e117c6268c4b003e0d4c177802d07b502de4c28047025a0e7426084bf0cee02da098c30f0ffe159c0c88a17135e117c467803f04d21ac435c8899079204b40e7898506a600b2096ca170f0213ec2d4402d8ffe180c01640d18ace117c0c880f7061e285c04e803f04d211dc6268c4b01a2007c26983db025a159c0c880f708ee0c3c068845f007e0d4c19a82e109de0b72096ca1b119626bc3ff86490c0503462b381910516285c01f8203130a039450680d1143613bc464810d0a1612b439840d1942e232c4d7810c813b00fc14586b10d720f24177820303c202741e4808d001e0cd43d0839d09e60384024844080830104068412b8a060b9c1a98680816f3134625820d016e10dc27682b4825316f42b44121901e286a08cc28d0775044e33c813c814716f4227409d86b609aa02fc46700bd01ae42888ad074d00c603582270062027405182bc821b23d41bd846104d1042615783aa820b11bc17541019422133412340fd9196260c40b83e081c7284422c8c8918e60524060810b01c503ee40281df14320fac0b480fb058e22cc522881f0c8503ee50b815112d6137a07bc45f084903d646d800481df119c4b4805f92d600fc02f40e99a7e1564019862281cb02fc2e140e381de16aa011ca1d0c820a2401181b681b7007c00d8a171c3e10ec07840d189e60382037c86910d601ba02fc32d06c6053c02f81af044102ce1a585d281570da450640a781860e1a04cc0fb01fa1af204bc00f1425020e30e85e3022d01ce2ac817880d30b240fb40678b3a2614447851880c70a9c167405d916616bc0ee40238cb6008c1914055942e) (q (ReplayFast.packedGroup 6 0x2832073c3411452119c01f8d3f01d2076c2ac838701ce1a3c61c8085098636940458627020608244158073008a015c6c78049015d039e003858d100203b40758a0d0b7222cc52285df0809039640080ed01d628342dc88b3148a101444a888f0381038e3e38a17119217542e287be81c3184c4c1866d0eba1b6c50b834112ce1aac3fd80cf01f2278c2c781cf040e01ac0a140df887610c404382590435012600383c9011a07cc07782e5009213cc06b40dd8aaa18a202bc5550ff636946e785610d4a0ce406f802100ae0104180899511ee1b2471a82951aa5036e15984eb09920b6a017cd8f005d035e04683c901c10056364801481ab05e42aa40d39422322412740ab98e6097c26c8650812f025c3d9404f8f9a013c055409787b222cc27a409194320204048404f81d6034c027402b8792023414d803f072e053c281802a8113230c04e4075851a003c1d7405780ae025c14440158112005403a40b3827602ca027c0a70a41006e0278a128033006400d40d1851a0392055c0a70155033635b8a1a819713343fc40c98232284a031c28d00c5031e0078482818b003c1f640bd801e0ec202ac3bd00aa0cc205dca13001e31cc06080530bda30e205bc2910b8d02c631e80970602015e05881b6801f003c02b40b3800a133c50b40b18cb6005432a40ab8752286a053c9d91435028e00a80c8813b00540584091802a024204cc015027d025e00a829e80430054010408f802a0cda040c01501fd01ee2c88a1a80f3100450d40718842286a033c015021d017e4d78a1a80b70f4450d404387c6286a01ec805143500c64678a1a805f2654020402d941a22cc2c5842d055e1732011c00712ba254c34c81d4802b008c0038a17005a26bc3ff80150f7a1e0c018401594260054389402789ca044200ac023000e283405f8027142201bc14d801502a2285c4d787ff112e26e4181802f0316124450180dd08f20e7c1c38332804f008c0038015142e00b44d787ff119e010c28688f900610056011802d0ffe285c00a88cf135e010c01380070a1a07cc1668031912e1e6c2e5882c802b284c50880150046001c05f8713141900563ff80150fa20c3401e8a0d112e172200ac06f0046285c46789af035600bc003803f004e016c0118007007e0ccc105832b06aa0054232803080b70cb402ac2cd043d00be011800706aa0d5c00a8491097200ba013c0270e262832027c2a9032d00c6248802f896a10dc1d540278046285c46789af004e010c50887c70f9a1f44003806f14260a341e783c511321ffc05f82ab060613ac24884a308de00bc3478015023a2914459804f110e286430085ff01a900be0118a17119e26bc0138043142201bc0038303094611bc2488a1309d626e415580bf0f8e1f4414683cf078a22643ff8015023a013c50c82a10046009c509802d142e233c4d781ab005e119c3e8806f000e28e444c87ff006220a4374403194220c0c4dc807f09221264251818b002a11bc0188423038624a40c082e10712000c02d404f87260bd416688bb011e11ac4ef404393b220a43124027942622643ff88830b9228340218023000e1ffc0638a17135e009c3198a110dd203343ca8582808700b444c87ff0046285c46789af0356001c2e486931116284c0638a19032a28340118a17119e001c508809302020aac18189b9094611bc457850d0d320f7c23389f103961fcc121830d023901066d2855512ed00f6011800705560c0c251846f023900c60d585a90a220b34160402d942e26bc3ff806f0046001c04684bb119e0a6c3b7802d14260ec40a883c9007e00c40118007142e233c4d7806f14260ec40a881ab07920a6c04684bb05fe00f4011800700de284c25d808d0ede1ffc3e880a7070e1ecc2a88316807b150402f81f8806328444ec86250e1a20a401881f305ce0b9401580aa8063285c46780550fc625540668882805b01bc0118007011a12ec030402b81760dfa00dc01700361422013c8db09a9008e50b8a13004628441a58191051600ac013802c8057001407a80a300860ad401589830079009e0118a1103da284c0218a19079a03f2011c023142500561ac83530029008e1a58023141a0aac15a402380460d2c02788b30b5e0a7440780711432285c46589d5118a0d2c0c88133055e03cc08989830cc6141a011c34b004e0fcc1fa84f3094a124c146819d020a01bc01183ab0102174415680310881009e146807114320d2c013819d0ffe0d2c084828d089e00b40c9838100ce260c1614027817e1a8401685bd00e228641a587ff004e01040008277032622cc03c807b0bd20722013c0bf051a0d2c350802680f722cc4ea87ff12820c4c03d87f704ca162c42982f7050a0b343bc8415121e11a203cca1913aa1ffc4a0866911ca2314142898308d101c60218a1280df025c02b406d8fa20be43f388ba804f0104013406791661b02020c0c5018613c413785bd141a00b41a5830f0082152c033806d00ce2014506802d055e0e044a0893280db01b44a4885a80db0d2c50c8a17119e26bc37e846103be20141f085450f9a01b450c8a17119e26bc26681690b7603ea036ca1113b21b5a033c68d00590106016868d00f60c3c2de8a0d0082019c3f98983131228644a4839305ea039c18e84e880cf2834020807b061e16f4402802d055e019c506806d08c2) (ReplayFast.packedGroup 6 0xec1968019008d007600280211432076450986ed003a0254052816900b2070c2798025005900760108a130dda13640e58021000a283445982cd03b200740b1850f04760abc04f867f014200c41768467007e0ef41684031942e00c400280eb14260a3400780390b2a05d426f8135025e06640a881cf10c2010a011c0211432008c179840701520cca011ca171432008c002803e80470cc419682cd08ce008c00c8047001500260048004808f00140018467059a03ac509800f051a00e42ca817509be04d409781510332073c021808d04320e72011c021000a285c509800f051a136401b8023008e072c2858a23018d008e0108477143207fc0b18771047e107c11d8a0d055e0be404d88b3004619c2019c015142d0086508801f0066285a009c02100ad0006000801280cf00041d1404f8002013a032c0010199018e00080a680bf0004034405b800203c202bc0010ae90146000869b14350136000807c8097000403d404980020b7a021c00100f100f600080708073000418d40378002097201ac00104c100ce00086108063000402f402b8002242a014c0010d45009e000879b1435008e000805a80430004021401f8002048200bc0010079005600080308017000440340058002285c00282608013119c01f832c800300045068712800300a400040079aa6006a000c0010e262832000c06f18e6008461381d101820024003803f1426009c0008a191c3e0a340068e35196634fc0198a171b9e02fc3478c390046021419e808b13ee15b400b800b00ea024406b836b09d61b0c09180b31aa6369400a400b8002387c6e78cb30042001c3478023142600340378c73184e30e4042808b0aaa002469f81d101820cf44fb80330ada363c00580450ac2005c71a87fb142e225c01b80b111ee004419c4017801234fc0038033196601bc6398021184e0744060868f00460cf44fb8a13001a30e4042808b0ada02fc01f80270002286470f828d1c6a155400b801f010e047c2e1871301ae0f146c7856101b600ac3a08017000e284c05f8e1f001a32cc50b806f18e6036c03f8c871346238c12680a301be10c4108804d035a018a015c22101560964126843101450086000800714260a340108081079200ac01c8035007d00e60158009000e00841e48a1300ea02f4046800101020a3427c836305ce00fc0e6832880571c4c5064021804200ac10080230012001c50b85f11aa603a46c78cb300de31cc509802101760cf44fb801b01ba00e47238e49087224d40158559000238d469f8dcf0022026402089950d92034c0e288c30d06321c4dc81b90366031c056843a807300ac6c78a170be2008405d8009000e354c07480011c3e38d4659806f18e6373c1008023067a27dc00d80dd008a02c447b8011067100ae3898a0c8043284c00380bf0e262832004ca13142e002427787fb00a1002650b8021141a00a41e18021176601bc506802914260a2c3ad8699000e000404880bf142e063c0c283031422321c639814901821fec3de8065067a1a0c2ac8cb313ee286470f80090cf60acc15382911b4a0a946c78e3511261554013818b07e2019c0158383142d00ae6a9802b0e461fec50b81d9070e070c17a88bb08d6157445a83d5024a21644f7402b8a0a00ac429885702aa285c3ce872d011100ae6a985591c3e363c4498007142e01bc21584e30a1626f4476857d1c920864296809d035a087446180ad046500863fd88b3148d006e69f812680330f644598019141900560c380148023155421f400b8ac218a2000c0010e262832000ca13001e00040088007017e02ec085801b1872002c65989f706321b0c2e38a1105560a342b486991b9e31cc6a989831b4a155401180d3030e285c039825b13e234fc70f87d10d92011401040238096168200dc0110002284450980071306285c46481d704b61c9c00d868f018616f450680490046119c2af84fd0c9a27b435f849c804706140038027007e284415484db0532079c0f181e911661fec4438899065a153426582ba8023285c130400180021a8c50b40019426285c51980070002030c015848f030a00fc4648039130608bc2af83dd03ca065a000c02b091e0614003803f0072260c00087cf0f9a27b4117846712ce25841ee826903fa07940648a0d0ff6278c003828d0cda260c3ae8613071e04a4459853d019e163c219874500d611b2000c0071192260c0008007051a05340114001802200043e0402b80561f4401c8a171192057c3e0402b9b4a003c6398c3900a6373c00680e30ab200e46a98983000e285c70f848f1466309c11781d1010a28a42618627020617dc69f80e901c220ac50680d5008a00843648cb30115008650b84cf1c3e15546d28dcf001e156400386390d4a0ce4010808f008238cc4ca8d8f017a13740154049800e0e1c22181da8073278c50b806f000e284c1468e1f18e6123c61381d10182260c6e7800d099e16342aa81d901c6354c65980e7142e260c12d8a1700de001c509828d001223242c681d9007e015c25d808d017a02bc1e4839702a20e1c28180490a22039405f80d10071015e0768d8f142e123c003806f1426038c2ac8d5301d234fc65989e31c3e31cc61381d10182373c00684cf0b1a155405f868f0c6630e4643808509861a0c04581030412061c3648083020e011402b40ed8e26))) (q (ReplayFast.packedGroup 4 0xc1c19c80410001004e50b8035143100460018471143200d450b400b8022000c3e887cd0f7a001401083c91426003c046828d142e00540058013000a008450b802b002a0f24509828d001e0e74122873b082e056c01f80c50a0623640e5815100fe1f8c522401380c2086428a815100aa00fa008c021000a284c146800f09ee000c3e884490f7a113421e827708ea161c151848480071f1c001400980c6004a001ca17006a00140108e1f142e1f3c00887cd009a354c3de80e91b4a1f445098cb3143238d400483c91132373c6c78555006e002c23b801d017e129c049839b048e02ec1b180030032042c03689f70036017c363872d02720e2a00ec899016a2832004ca19142e1f3c00887cd009a1f44509800906b200dc23b86ed141a1c4a004c011102e1f3c3de87d1142e0024024800b02b20b3419940118b66001401080eb1aa61ef407487cd1b4a284c6598033009e00741e488990096373c6c78a4507b215541648a0d00fe0f7c05f84a70176042c4fb801b00220ce41b08022803b001407580330f9e013c50987d1003a0d6450b803708ee019c50c86ed01b1008e50b8e1f006a10ec71a805a803b00cc02787bd0f9e1f4400e8a170069007650b8023001600840028a130012286407580cb007204d419982cd00ee137c0a880c7003a) (q (ReplayFast.packedGroup 3 0x1c4c985590d9203741368045067200bc000400380060cbc5d985af004d001600b80030f6622cc0028a13141a02fc002802114260aa40c285cc8017008400284a7141a000c02e4009800a0084004801f0006285c01e84a70c162832004ca17004200141e4801f1426003c0468003051a00540048021000a000c00f84a7141a22cc3d94009801214340308467007e25ac0f9812b03b60b9405c84f3012d0026002850d073a07ca001c01f00221f1c3de87cd0f9e002c6c78003142e00240098dcf000a354c0748cb31426003c639847d1872014c08589f7000e037470f800d0fe6285c0328c2703a2130c069899304da) (ReplayFast.packedGroup 1 0x144509800f18e6001461c80531966000c05b833d13ee002c6a98dcf0012363c50b8e1f005200541e180d31a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008a000000400800020000000000000100440a0000024200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008a000000400800020000000000000100440a0000024200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008a000000400800020000000000000100440a0000024200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 77, 79, 86, 90, 100, 157, 175, 186, 213, 215, 219, 235, 250] 0x400080008a000000400800020000000000000100440a0000024200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
